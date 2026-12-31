import Restricted.WayAgain
import Restricted.WayProgram
import Restricted.WayTwice
import Restricted.WayPlanted
import Restricted.WayLand
import Restricted.WayJoin
import Restricted.WayWitness
import Restricted.Planted
import Restricted.Run
import Restricted.Mret
import Restricted.Reading
import Restricted.Box
import Restricted.Many
open Restricted

#print axioms user_step
#print axioms user_step_rights
#print axioms fields_always
#print axioms fields_no_trap
#print axioms many_steps
#print axioms machine_ready
#print axioms run_add
#print axioms run_jump
#print axioms run_load
#print axioms run_store
#print axioms run_csr
#print axioms run_csr_mstatus
#print axioms run_ecall
#print axioms run_ecall_delegated
#print axioms planted_no_trap
#print axioms planted_mtvec_changes
#print axioms planted_mepc_kept
#print axioms planted_write_mtvec
#print axioms run_csrw_mstatus
#print axioms run_mret
#print axioms run_store_closed
#print axioms user_step_confined
#print axioms many_steps_confined
#print axioms confined_witness
#print axioms closed_confined
#print axioms planted_no_write
#print axioms planted_no_region
#print axioms mret_to_user
#print axioms mret_witness
#print axioms planted_wrong_entry
#print axioms same_step
#print axioms same_run
#print axioms same_step_witness
#print axioms read_witness
#print axioms planted_read
#print axioms box_stay
#print axioms box_witness
#print axioms user_step_devices
#print axioms planted_no_away
#print axioms down_ok
#print axioms down_witness
#print axioms up_run
#print axioms box_trip
#print axioms step_off
#print axioms planted_a0_kept
#print axioms planted_mtvec_kept
#print axioms planted_no_alarm
#print axioms next_trip
#print axioms flush_all
#print axioms timer_step
#print axioms two_trips
#print axioms planted_left_open
#print axioms planted_interrupts_on
#print axioms ecall_trip
#print axioms planted_swapped
#print axioms planted_mepc
#print axioms planted_outside
