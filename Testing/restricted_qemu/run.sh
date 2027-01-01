set -e
riscv64-linux-gnu-gcc -march=rv64imac_zicsr_zifencei -mabi=lp64 -mcmodel=medany -O1 -ffreestanding -fno-pic -nostdlib -static -Wl,-Ttext=0x80000000,--build-id=none -o t.elf start.S box.S main.c
riscv64-linux-gnu-nm t.elf | grep -E " (_start|down|secret|stacktop)$"
timeout 60 qemu-system-riscv64 -M virt -bios none -nographic -monitor none -serial stdio -kernel t.elf
