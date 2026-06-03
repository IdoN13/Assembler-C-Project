org 100h

start:
	mov dx, msg
	mov ah, 09h
	int 21h
	mov ax, 4c00h
	int 21h

msg:
	db "Hello from the assembler.$"
