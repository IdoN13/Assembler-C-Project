#define _CRT_SECURE_NO_WARNINGS

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_LINE 512
#define MAX_LABELS 1024
#define MAX_OUTPUT 65536
#define MAX_ERROR 160

typedef enum {
	OPERAND_NONE,
	OPERAND_REGISTER,
	OPERAND_IMMEDIATE,
	OPERAND_LABEL,
	OPERAND_MEMORY
} OperandKind;

typedef enum {
	MEM_DIRECT,
	MEM_BX_SI,
	MEM_BX_DI,
	MEM_BP_SI,
	MEM_BP_DI,
	MEM_SI,
	MEM_DI,
	MEM_BP,
	MEM_BX
} MemoryKind;

typedef struct {
	char name[8];
	int code;
	int width;
} RegisterInfo;

typedef struct {
	OperandKind kind;
	int width;
	int reg;
	int value;
	char label[64];
	MemoryKind mem_kind;
	int displacement;
} Operand;

typedef struct {
	char mnemonic[16];
	Operand operands[2];
	int operand_count;
} Instruction;

typedef struct {
	char name[64];
	unsigned short address;
} Label;

typedef struct {
	Label labels[MAX_LABELS];
	int label_count;
	unsigned short origin;
} AssemblerState;

static const RegisterInfo registers[] = {
	{ "al", 0, 1 }, { "cl", 1, 1 }, { "dl", 2, 1 }, { "bl", 3, 1 },
	{ "ah", 4, 1 }, { "ch", 5, 1 }, { "dh", 6, 1 }, { "bh", 7, 1 },
	{ "ax", 0, 2 }, { "cx", 1, 2 }, { "dx", 2, 2 }, { "bx", 3, 2 },
	{ "sp", 4, 2 }, { "bp", 5, 2 }, { "si", 6, 2 }, { "di", 7, 2 }
};

static void lower_string(char* text);
static void trim(char* text);
static void strip_comment(char* line);
static int read_line(FILE* file, char* line, size_t line_size);
static int parse_number(const char* text, int* value);
static int parse_register(const char* text, int* code, int* width);
static int parse_operand(char* text, Operand* operand);
static int parse_instruction(char* text, Instruction* instruction);
static int split_label(char* line, char* label, char** rest);
static int add_label(AssemblerState* state, const char* name, unsigned short address, char* error);
static int find_label(AssemblerState* state, const char* name, unsigned short* address);
static int parse_data_size(char* line, int width, char* error);
static int encode_data(char* line, int width, unsigned char* output, int* out_size, char* error);
static int statement_size(AssemblerState* state, char* statement, unsigned short pc, char* error);
static int encode_statement(AssemblerState* state, char* statement, unsigned short pc, unsigned char* output, int* out_size, char* error);
static int first_pass(const char* input_path, AssemblerState* state, unsigned short* final_pc);
static int second_pass(const char* input_path, const char* output_path, AssemblerState* state, unsigned short* bytes_written);
static int assemble_file(const char* input_path, const char* output_path);

static int encode_instruction(AssemblerState* state, Instruction* instruction, unsigned short pc, unsigned char* output, int* out_size, char* error);
static int instruction_size(AssemblerState* state, Instruction* instruction, unsigned short pc, int* size, char* error);
static int encode_modrm_operand(unsigned char* output, int offset, int reg_field, Operand* operand, AssemblerState* state, char* error);
static int modrm_operand_size(Operand* operand);
static int resolve_value(AssemblerState* state, Operand* operand, unsigned short* value);

static void lower_string(char* text) {
	size_t i;

	for (i = 0; text[i] != '\0'; i++) {
		text[i] = (char)tolower((unsigned char)text[i]);
	}
}

static void trim(char* text) {
	char* start = text;
	char* end;

	while (*start == ' ' || *start == '\t') {
		start++;
	}

	if (start != text) {
		memmove(text, start, strlen(start) + 1);
	}

	end = text + strlen(text);
	while (end > text && (end[-1] == ' ' || end[-1] == '\t' || end[-1] == '\r' || end[-1] == '\n')) {
		end--;
	}
	*end = '\0';
}

static void strip_comment(char* line) {
	int in_string = 0;
	size_t i;

	for (i = 0; line[i] != '\0'; i++) {
		if (line[i] == '"') {
			in_string = !in_string;
		}
		else if (!in_string && line[i] == ';') {
			line[i] = '\0';
			return;
		}
	}
}

static int read_line(FILE* file, char* line, size_t line_size) {
	if (fgets(line, (int)line_size, file) == NULL) {
		return 0;
	}

	line[strcspn(line, "\r\n")] = '\0';
	return 1;
}

static int parse_number(const char* text, int* value) {
	char buffer[64];
	char* end;
	size_t length;
	int base = 0;

	memset(buffer, 0, sizeof(buffer));
	strncpy(buffer, text, sizeof(buffer) - 1);
	trim(buffer);

	length = strlen(buffer);
	if (length == 0) {
		return 0;
	}

	if (buffer[length - 1] == 'h' || buffer[length - 1] == 'H') {
		buffer[length - 1] = '\0';
		base = 16;
	}

	*value = (int)strtol(buffer, &end, base);
	return *end == '\0';
}

static int parse_register(const char* text, int* code, int* width) {
	size_t i;

	for (i = 0; i < sizeof(registers) / sizeof(registers[0]); i++) {
		if (strcmp(text, registers[i].name) == 0) {
			*code = registers[i].code;
			*width = registers[i].width;
			return 1;
		}
	}

	return 0;
}

static int valid_label_name(const char* text) {
	size_t i;

	if (!isalpha((unsigned char)text[0]) && text[0] != '_') {
		return 0;
	}

	for (i = 1; text[i] != '\0'; i++) {
		if (!isalnum((unsigned char)text[i]) && text[i] != '_') {
			return 0;
		}
	}

	return 1;
}

static int parse_memory(char* text, Operand* operand) {
	char inside[96];
	char* left;
	char* right;
	int value;

	if (text[0] != '[') {
		return 0;
	}

	right = strrchr(text, ']');
	if (right == NULL || right[1] != '\0') {
		return 0;
	}

	memset(inside, 0, sizeof(inside));
	strncpy(inside, text + 1, (size_t)(right - text - 1));
	trim(inside);
	lower_string(inside);

	operand->kind = OPERAND_MEMORY;
	operand->width = 0;
	operand->displacement = 0;
	operand->label[0] = '\0';

	if (strcmp(inside, "bx+si") == 0) operand->mem_kind = MEM_BX_SI;
	else if (strcmp(inside, "bx+di") == 0) operand->mem_kind = MEM_BX_DI;
	else if (strcmp(inside, "bp+si") == 0) operand->mem_kind = MEM_BP_SI;
	else if (strcmp(inside, "bp+di") == 0) operand->mem_kind = MEM_BP_DI;
	else if (strcmp(inside, "si") == 0) operand->mem_kind = MEM_SI;
	else if (strcmp(inside, "di") == 0) operand->mem_kind = MEM_DI;
	else if (strcmp(inside, "bp") == 0) operand->mem_kind = MEM_BP;
	else if (strcmp(inside, "bx") == 0) operand->mem_kind = MEM_BX;
	else {
		operand->mem_kind = MEM_DIRECT;
		if (parse_number(inside, &value)) {
			operand->displacement = value;
		}
		else if (valid_label_name(inside)) {
			strcpy(operand->label, inside);
		}
		else {
			return 0;
		}
		return 1;
	}

	left = strchr(inside, '+');
	if (left != NULL && strchr(left + 1, '+') != NULL) {
		return 0;
	}

	return 1;
}

static int parse_operand(char* text, Operand* operand) {
	int value;

	memset(operand, 0, sizeof(*operand));
	trim(text);
	lower_string(text);

	if (*text == '\0') {
		return 0;
	}

	if (parse_memory(text, operand)) {
		return 1;
	}

	if (parse_register(text, &operand->reg, &operand->width)) {
		operand->kind = OPERAND_REGISTER;
		return 1;
	}

	if (parse_number(text, &value)) {
		operand->kind = OPERAND_IMMEDIATE;
		operand->value = value;
		return 1;
	}

	if (valid_label_name(text)) {
		operand->kind = OPERAND_LABEL;
		strcpy(operand->label, text);
		return 1;
	}

	return 0;
}

static int parse_instruction(char* text, Instruction* instruction) {
	char buffer[MAX_LINE];
	char* space;
	char* args;
	char* comma;

	memset(instruction, 0, sizeof(*instruction));
	memset(buffer, 0, sizeof(buffer));
	strncpy(buffer, text, sizeof(buffer) - 1);
	trim(buffer);

	space = strpbrk(buffer, " \t");
	if (space == NULL) {
		lower_string(buffer);
		strncpy(instruction->mnemonic, buffer, sizeof(instruction->mnemonic) - 1);
		return 1;
	}

	*space = '\0';
	lower_string(buffer);
	strncpy(instruction->mnemonic, buffer, sizeof(instruction->mnemonic) - 1);

	args = space + 1;
	trim(args);

	comma = strchr(args, ',');
	if (comma == NULL) {
		if (!parse_operand(args, &instruction->operands[0])) {
			return 0;
		}
		instruction->operand_count = 1;
		return 1;
	}

	*comma = '\0';
	if (!parse_operand(args, &instruction->operands[0])) {
		return 0;
	}
	if (!parse_operand(comma + 1, &instruction->operands[1])) {
		return 0;
	}

	instruction->operand_count = 2;
	return 1;
}

static int split_label(char* line, char* label, char** rest) {
	char* colon = strchr(line, ':');

	label[0] = '\0';
	*rest = line;

	if (colon == NULL) {
		return 1;
	}

	*colon = '\0';
	trim(line);
	lower_string(line);

	if (!valid_label_name(line)) {
		return 0;
	}

	strcpy(label, line);
	*rest = colon + 1;
	trim(*rest);
	return 1;
}

static int add_label(AssemblerState* state, const char* name, unsigned short address, char* error) {
	int i;

	for (i = 0; i < state->label_count; i++) {
		if (strcmp(state->labels[i].name, name) == 0) {
			snprintf(error, MAX_ERROR, "duplicate label '%s'", name);
			return 0;
		}
	}

	if (state->label_count >= MAX_LABELS) {
		snprintf(error, MAX_ERROR, "too many labels");
		return 0;
	}

	strcpy(state->labels[state->label_count].name, name);
	state->labels[state->label_count].address = address;
	state->label_count++;
	return 1;
}

static int find_label(AssemblerState* state, const char* name, unsigned short* address) {
	int i;

	for (i = 0; i < state->label_count; i++) {
		if (strcmp(state->labels[i].name, name) == 0) {
			*address = state->labels[i].address;
			return 1;
		}
	}

	return 0;
}

static int parse_data_size(char* line, int width, char* error) {
	char buffer[MAX_LINE];
	char* args;
	char* token;
	int size = 0;

	memset(buffer, 0, sizeof(buffer));
	strncpy(buffer, line, sizeof(buffer) - 1);
	args = strpbrk(buffer, " \t");

	if (args == NULL) {
		snprintf(error, MAX_ERROR, "data directive has no values");
		return -1;
	}

	args++;
	token = strtok(args, ",");
	while (token != NULL) {
		trim(token);
		if (token[0] == '"') {
			if (width != 1 || token[strlen(token) - 1] != '"') {
				snprintf(error, MAX_ERROR, "strings are only supported in db");
				return -1;
			}
			size += (int)strlen(token) - 2;
		}
		else {
			int value;
			if (!parse_number(token, &value)) {
				snprintf(error, MAX_ERROR, "invalid data value '%s'", token);
				return -1;
			}
			size += width;
		}
		token = strtok(NULL, ",");
	}

	return size;
}

static int encode_data(char* line, int width, unsigned char* output, int* out_size, char* error) {
	char buffer[MAX_LINE];
	char* args;
	char* token;
	int count = 0;

	memset(buffer, 0, sizeof(buffer));
	strncpy(buffer, line, sizeof(buffer) - 1);
	args = strpbrk(buffer, " \t");

	if (args == NULL) {
		snprintf(error, MAX_ERROR, "data directive has no values");
		return 0;
	}

	args++;
	token = strtok(args, ",");
	while (token != NULL) {
		int value;
		trim(token);

		if (token[0] == '"') {
			size_t i;
			size_t length = strlen(token);

			if (width != 1 || length < 2 || token[length - 1] != '"') {
				snprintf(error, MAX_ERROR, "invalid string in data directive");
				return 0;
			}

			for (i = 1; i + 1 < length; i++) {
				output[count++] = (unsigned char)token[i];
			}
		}
		else {
			if (!parse_number(token, &value)) {
				snprintf(error, MAX_ERROR, "invalid data value '%s'", token);
				return 0;
			}

			output[count++] = (unsigned char)(value & 0xff);
			if (width == 2) {
				output[count++] = (unsigned char)((value >> 8) & 0xff);
			}
		}

		token = strtok(NULL, ",");
	}

	*out_size = count;
	return 1;
}

static int is_data_directive(const char* statement, int* width) {
	char token[16];
	int i = 0;

	while (statement[i] != '\0' && !isspace((unsigned char)statement[i]) && i + 1 < (int)sizeof(token)) {
		token[i] = (char)tolower((unsigned char)statement[i]);
		i++;
	}
	token[i] = '\0';

	if (strcmp(token, "db") == 0 || strcmp(token, ".byte") == 0) {
		*width = 1;
		return 1;
	}
	if (strcmp(token, "dw") == 0 || strcmp(token, ".word") == 0) {
		*width = 2;
		return 1;
	}

	return 0;
}

static int parse_org(char* statement, unsigned short* origin) {
	char buffer[MAX_LINE];
	char* args;
	int value;

	memset(buffer, 0, sizeof(buffer));
	strncpy(buffer, statement, sizeof(buffer) - 1);
	lower_string(buffer);

	if (strncmp(buffer, "org", 3) != 0 || !isspace((unsigned char)buffer[3])) {
		return 0;
	}

	args = buffer + 3;
	trim(args);
	if (!parse_number(args, &value)) {
		return -1;
	}

	*origin = (unsigned short)value;
	return 1;
}

static int resolve_value(AssemblerState* state, Operand* operand, unsigned short* value) {
	if (operand->kind == OPERAND_LABEL) {
		return find_label(state, operand->label, value);
	}

	if (operand->kind == OPERAND_MEMORY && operand->label[0] != '\0') {
		return find_label(state, operand->label, value);
	}

	*value = (unsigned short)(operand->kind == OPERAND_MEMORY ? operand->displacement : operand->value);
	return 1;
}

static int modrm_operand_size(Operand* operand) {
	if (operand->kind == OPERAND_REGISTER) {
		return 1;
	}

	if (operand->kind == OPERAND_MEMORY && operand->mem_kind == MEM_DIRECT) {
		return 3;
	}

	return 1;
}

static int memory_rm_code(MemoryKind kind) {
	switch (kind) {
	case MEM_BX_SI: return 0;
	case MEM_BX_DI: return 1;
	case MEM_BP_SI: return 2;
	case MEM_BP_DI: return 3;
	case MEM_SI: return 4;
	case MEM_DI: return 5;
	case MEM_BP: return 6;
	case MEM_BX: return 7;
	default: return 6;
	}
}

static int encode_modrm_operand(unsigned char* output, int offset, int reg_field, Operand* operand, AssemblerState* state, char* error) {
	unsigned short value;

	if (operand->kind == OPERAND_REGISTER) {
		output[offset] = (unsigned char)(0xc0 | (reg_field << 3) | operand->reg);
		return 1;
	}

	if (operand->kind != OPERAND_MEMORY) {
		snprintf(error, MAX_ERROR, "expected register or memory operand");
		return -1;
	}

	if (operand->mem_kind == MEM_DIRECT) {
		if (!resolve_value(state, operand, &value)) {
			snprintf(error, MAX_ERROR, "undefined label '%s'", operand->label);
			return -1;
		}
		output[offset] = (unsigned char)((reg_field << 3) | 6);
		output[offset + 1] = (unsigned char)(value & 0xff);
		output[offset + 2] = (unsigned char)((value >> 8) & 0xff);
		return 3;
	}

	output[offset] = (unsigned char)((reg_field << 3) | memory_rm_code(operand->mem_kind));
	return 1;
}

static int instruction_size(AssemblerState* state, Instruction* instruction, unsigned short pc, int* size, char* error) {
	Operand* a = &instruction->operands[0];
	Operand* b = &instruction->operands[1];
	(void)state;
	(void)pc;

	if (strcmp(instruction->mnemonic, "nop") == 0 || strcmp(instruction->mnemonic, "hlt") == 0 || strcmp(instruction->mnemonic, "ret") == 0) {
		*size = 1;
		return 1;
	}

	if (strcmp(instruction->mnemonic, "int") == 0) {
		*size = 2;
		return instruction->operand_count == 1;
	}

	if (strcmp(instruction->mnemonic, "jmp") == 0 || strcmp(instruction->mnemonic, "call") == 0) {
		*size = 3;
		return instruction->operand_count == 1;
	}

	if (strcmp(instruction->mnemonic, "je") == 0 || strcmp(instruction->mnemonic, "jz") == 0 ||
		strcmp(instruction->mnemonic, "jne") == 0 || strcmp(instruction->mnemonic, "jnz") == 0 ||
		strcmp(instruction->mnemonic, "jc") == 0 || strcmp(instruction->mnemonic, "jnc") == 0) {
		*size = 2;
		return instruction->operand_count == 1;
	}

	if (strcmp(instruction->mnemonic, "push") == 0 || strcmp(instruction->mnemonic, "pop") == 0) {
		*size = 1;
		return instruction->operand_count == 1 && a->kind == OPERAND_REGISTER && a->width == 2;
	}

	if (strcmp(instruction->mnemonic, "inc") == 0 || strcmp(instruction->mnemonic, "dec") == 0) {
		if (instruction->operand_count != 1 || a->kind != OPERAND_REGISTER) {
			snprintf(error, MAX_ERROR, "%s expects one register operand", instruction->mnemonic);
			return 0;
		}
		*size = a->width == 2 ? 1 : 2;
		return 1;
	}

	if (strcmp(instruction->mnemonic, "mov") == 0) {
		if (instruction->operand_count != 2) {
			return 0;
		}
		if (a->kind == OPERAND_REGISTER && (b->kind == OPERAND_IMMEDIATE || b->kind == OPERAND_LABEL)) {
			*size = a->width == 1 ? 2 : 3;
			return 1;
		}
		if ((a->kind == OPERAND_REGISTER && (b->kind == OPERAND_REGISTER || b->kind == OPERAND_MEMORY)) ||
			(a->kind == OPERAND_MEMORY && b->kind == OPERAND_REGISTER)) {
			*size = 1 + modrm_operand_size(a->kind == OPERAND_MEMORY ? a : b);
			return 1;
		}
	}

	if (strcmp(instruction->mnemonic, "add") == 0 || strcmp(instruction->mnemonic, "sub") == 0 || strcmp(instruction->mnemonic, "cmp") == 0) {
		if (instruction->operand_count != 2 || a->kind != OPERAND_REGISTER) {
			return 0;
		}
		if (b->kind == OPERAND_REGISTER) {
			*size = 2;
			return a->width == b->width;
		}
		if (b->kind == OPERAND_IMMEDIATE) {
			*size = a->width == 1 ? 3 : 4;
			return 1;
		}
	}

	snprintf(error, MAX_ERROR, "unsupported instruction '%s'", instruction->mnemonic);
	return 0;
}

static int encode_jump(AssemblerState* state, Instruction* instruction, unsigned short pc, unsigned char opcode, int size, unsigned char* output, char* error) {
	unsigned short target;
	int displacement;

	if (!resolve_value(state, &instruction->operands[0], &target)) {
		snprintf(error, MAX_ERROR, "undefined label '%s'", instruction->operands[0].label);
		return 0;
	}

	displacement = (int)target - (int)(pc + size);
	output[0] = opcode;

	if (size == 2) {
		if (displacement < -128 || displacement > 127) {
			snprintf(error, MAX_ERROR, "short jump target is out of range");
			return 0;
		}
		output[1] = (unsigned char)(displacement & 0xff);
	}
	else {
		output[1] = (unsigned char)(displacement & 0xff);
		output[2] = (unsigned char)((displacement >> 8) & 0xff);
	}

	return 1;
}

static int encode_instruction(AssemblerState* state, Instruction* instruction, unsigned short pc, unsigned char* output, int* out_size, char* error) {
	Operand* a = &instruction->operands[0];
	Operand* b = &instruction->operands[1];
	int written;

	if (strcmp(instruction->mnemonic, "nop") == 0) {
		output[0] = 0x90;
		*out_size = 1;
		return 1;
	}

	if (strcmp(instruction->mnemonic, "hlt") == 0) {
		output[0] = 0xf4;
		*out_size = 1;
		return 1;
	}

	if (strcmp(instruction->mnemonic, "ret") == 0) {
		output[0] = 0xc3;
		*out_size = 1;
		return 1;
	}

	if (strcmp(instruction->mnemonic, "int") == 0) {
		output[0] = 0xcd;
		output[1] = (unsigned char)(a->value & 0xff);
		*out_size = 2;
		return 1;
	}

	if (strcmp(instruction->mnemonic, "jmp") == 0) {
		*out_size = 3;
		return encode_jump(state, instruction, pc, 0xe9, 3, output, error);
	}

	if (strcmp(instruction->mnemonic, "call") == 0) {
		*out_size = 3;
		return encode_jump(state, instruction, pc, 0xe8, 3, output, error);
	}

	if (strcmp(instruction->mnemonic, "je") == 0 || strcmp(instruction->mnemonic, "jz") == 0) {
		*out_size = 2;
		return encode_jump(state, instruction, pc, 0x74, 2, output, error);
	}
	if (strcmp(instruction->mnemonic, "jne") == 0 || strcmp(instruction->mnemonic, "jnz") == 0) {
		*out_size = 2;
		return encode_jump(state, instruction, pc, 0x75, 2, output, error);
	}
	if (strcmp(instruction->mnemonic, "jc") == 0) {
		*out_size = 2;
		return encode_jump(state, instruction, pc, 0x72, 2, output, error);
	}
	if (strcmp(instruction->mnemonic, "jnc") == 0) {
		*out_size = 2;
		return encode_jump(state, instruction, pc, 0x73, 2, output, error);
	}

	if (strcmp(instruction->mnemonic, "push") == 0) {
		output[0] = (unsigned char)(0x50 + a->reg);
		*out_size = 1;
		return 1;
	}

	if (strcmp(instruction->mnemonic, "pop") == 0) {
		output[0] = (unsigned char)(0x58 + a->reg);
		*out_size = 1;
		return 1;
	}

	if (strcmp(instruction->mnemonic, "inc") == 0 || strcmp(instruction->mnemonic, "dec") == 0) {
		if (a->width == 2) {
			output[0] = (unsigned char)((strcmp(instruction->mnemonic, "inc") == 0 ? 0x40 : 0x48) + a->reg);
			*out_size = 1;
			return 1;
		}
		output[0] = 0xfe;
		output[1] = (unsigned char)(0xc0 | ((strcmp(instruction->mnemonic, "inc") == 0 ? 0 : 1) << 3) | a->reg);
		*out_size = 2;
		return 1;
	}

	if (strcmp(instruction->mnemonic, "mov") == 0) {
		if (a->kind == OPERAND_REGISTER && (b->kind == OPERAND_IMMEDIATE || b->kind == OPERAND_LABEL)) {
			unsigned short value;

			if (!resolve_value(state, b, &value)) {
				snprintf(error, MAX_ERROR, "undefined label '%s'", b->label);
				return 0;
			}

			output[0] = (unsigned char)((a->width == 1 ? 0xb0 : 0xb8) + a->reg);
			output[1] = (unsigned char)(value & 0xff);
			if (a->width == 2) {
				output[2] = (unsigned char)((value >> 8) & 0xff);
				*out_size = 3;
			}
			else {
				*out_size = 2;
			}
			return 1;
		}

		if (a->kind == OPERAND_REGISTER && (b->kind == OPERAND_REGISTER || b->kind == OPERAND_MEMORY)) {
			output[0] = (unsigned char)(a->width == 1 ? 0x8a : 0x8b);
			written = encode_modrm_operand(output, 1, a->reg, b, state, error);
			if (written < 0) return 0;
			*out_size = 1 + written;
			return 1;
		}

		if (a->kind == OPERAND_MEMORY && b->kind == OPERAND_REGISTER) {
			output[0] = (unsigned char)(b->width == 1 ? 0x88 : 0x89);
			written = encode_modrm_operand(output, 1, b->reg, a, state, error);
			if (written < 0) return 0;
			*out_size = 1 + written;
			return 1;
		}
	}

	if (strcmp(instruction->mnemonic, "add") == 0 || strcmp(instruction->mnemonic, "sub") == 0 || strcmp(instruction->mnemonic, "cmp") == 0) {
		int group_code = strcmp(instruction->mnemonic, "add") == 0 ? 0 : strcmp(instruction->mnemonic, "sub") == 0 ? 5 : 7;

		if (b->kind == OPERAND_REGISTER) {
			int base = strcmp(instruction->mnemonic, "add") == 0 ? 0x00 : strcmp(instruction->mnemonic, "sub") == 0 ? 0x28 : 0x38;
			output[0] = (unsigned char)(base + (a->width == 2 ? 1 : 0));
			output[1] = (unsigned char)(0xc0 | (b->reg << 3) | a->reg);
			*out_size = 2;
			return 1;
		}

		if (b->kind == OPERAND_IMMEDIATE) {
			output[0] = (unsigned char)(a->width == 1 ? 0x80 : 0x81);
			output[1] = (unsigned char)(0xc0 | (group_code << 3) | a->reg);
			output[2] = (unsigned char)(b->value & 0xff);
			if (a->width == 2) {
				output[3] = (unsigned char)((b->value >> 8) & 0xff);
				*out_size = 4;
			}
			else {
				*out_size = 3;
			}
			return 1;
		}
	}

	snprintf(error, MAX_ERROR, "unsupported instruction '%s'", instruction->mnemonic);
	return 0;
}

static int statement_size(AssemblerState* state, char* statement, unsigned short pc, char* error) {
	int width;
	int org_result;
	Instruction instruction;
	int size;
	unsigned short origin;

	org_result = parse_org(statement, &origin);
	if (org_result == 1) {
		state->origin = origin;
		return 0;
	}
	if (org_result == -1) {
		snprintf(error, MAX_ERROR, "invalid org value");
		return -1;
	}

	if (is_data_directive(statement, &width)) {
		return parse_data_size(statement, width, error);
	}

	if (!parse_instruction(statement, &instruction)) {
		snprintf(error, MAX_ERROR, "could not parse statement");
		return -1;
	}

	if (!instruction_size(state, &instruction, pc, &size, error)) {
		return -1;
	}

	return size;
}

static int encode_statement(AssemblerState* state, char* statement, unsigned short pc, unsigned char* output, int* out_size, char* error) {
	int width;
	Instruction instruction;
	unsigned short origin;
	int org_result;

	*out_size = 0;

	org_result = parse_org(statement, &origin);
	if (org_result == 1) {
		return 1;
	}

	if (is_data_directive(statement, &width)) {
		return encode_data(statement, width, output, out_size, error);
	}

	if (!parse_instruction(statement, &instruction)) {
		snprintf(error, MAX_ERROR, "could not parse statement");
		return 0;
	}

	return encode_instruction(state, &instruction, pc, output, out_size, error);
}

static int first_pass(const char* input_path, AssemblerState* state, unsigned short* final_pc) {
	FILE* file = fopen(input_path, "r");
	char line[MAX_LINE];
	unsigned int pc = 0;
	int line_number = 0;

	if (file == NULL) {
		printf("error: could not open %s\n", input_path);
		return 0;
	}

	while (read_line(file, line, sizeof(line))) {
		char label[64];
		char* statement;
		char error[MAX_ERROR];
		int size;

		line_number++;
		strip_comment(line);
		trim(line);

		if (line[0] == '\0') {
			continue;
		}

		if (!split_label(line, label, &statement)) {
			printf("line %d: invalid label\n", line_number);
			fclose(file);
			return 0;
		}

		if (label[0] != '\0' && !add_label(state, label, (unsigned short)(state->origin + pc), error)) {
			printf("line %d: %s\n", line_number, error);
			fclose(file);
			return 0;
		}

		if (statement[0] == '\0') {
			continue;
		}

		size = statement_size(state, statement, pc, error);
		if (size < 0) {
			printf("line %d: %s\n", line_number, error);
			fclose(file);
			return 0;
		}

		pc += (unsigned int)size;
		if (pc >= MAX_OUTPUT) {
			printf("line %d: output is too large\n", line_number);
			fclose(file);
			return 0;
		}
	}

	fclose(file);
	*final_pc = (unsigned short)pc;
	return 1;
}

static int second_pass(const char* input_path, const char* output_path, AssemblerState* state, unsigned short* bytes_written) {
	FILE* input = fopen(input_path, "r");
	FILE* output_file;
	char line[MAX_LINE];
	unsigned short pc = 0;
	int line_number = 0;

	if (input == NULL) {
		printf("error: could not open %s\n", input_path);
		return 0;
	}

	output_file = fopen(output_path, "wb");
	if (output_file == NULL) {
		printf("error: could not create %s\n", output_path);
		fclose(input);
		return 0;
	}

	while (read_line(input, line, sizeof(line))) {
		char label[64];
		char* statement;
		char error[MAX_ERROR];
		unsigned char bytes[256];
		int size = 0;

		line_number++;
		strip_comment(line);
		trim(line);

		if (line[0] == '\0') {
			continue;
		}

		if (!split_label(line, label, &statement)) {
			printf("line %d: invalid label\n", line_number);
			fclose(input);
			fclose(output_file);
			return 0;
		}

		if (statement[0] == '\0') {
			continue;
		}

		if (!encode_statement(state, statement, (unsigned short)(state->origin + pc), bytes, &size, error)) {
			printf("line %d: %s\n", line_number, error);
			fclose(input);
			fclose(output_file);
			return 0;
		}

		if (size > 0 && fwrite(bytes, 1, size, output_file) != (size_t)size) {
			printf("line %d: write failed\n", line_number);
			fclose(input);
			fclose(output_file);
			return 0;
		}

		pc = (unsigned short)(pc + size);
	}

	fclose(input);
	fclose(output_file);
	*bytes_written = pc;
	return 1;
}

static int assemble_file(const char* input_path, const char* output_path) {
	AssemblerState state;
	unsigned short final_pc;
	unsigned short bytes_written;

	memset(&state, 0, sizeof(state));

	if (!first_pass(input_path, &state, &final_pc)) {
		return 0;
	}

	if (!second_pass(input_path, output_path, &state, &bytes_written)) {
		return 0;
	}

	printf("assembled %u bytes to %s\n", bytes_written, output_path);
	printf("labels: %d\n", state.label_count);
	return 1;
}

int main(int argc, char** argv) {
	const char* output_path;

	if (argc < 2 || argc > 3) {
		printf("usage: assembler <input.asm> [output.bin]\n");
		return 1;
	}

	output_path = argc == 3 ? argv[2] : "out.bin";
	return assemble_file(argv[1], output_path) ? 0 : 1;
}
