From L3 Require Import b2_to_e25_far2 e105_to_e707_train e20_to_ex5_tie e26_to_e485_digits e27_to_xv8_fall e33_to_e115_p10 e38_to_e772_index
 e39_to_w08_pow e477_to_f03_head e708_to_e709_stage e708_to_x04_series e74_to_e196_spill e79_to_e455_front e83_to_e89_tokj e89_to_e701_range
 e92_to_e509_factor e94_to_e134_era v20_to_xm9_room xd9_to_xv3_route.
From BusyCoq Require TM.
From L3 Require lin3e9_inv lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require lin3e221_loop lin3e35_kap lin3e36_res lin3e108_l1s lin3e9_unit lin3e368_origin lin3e705_end lin3e134_tok lin3e134_pat lin3e478_seed.
Import lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e9_unit lin3e137_cnt lin3e134_fast
 lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3e705_end lin3f01_tight lin3f01_trail lin3e134_tok lin3e134_pat lin3e108_l1b
 lin3e134_end lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
From Coq Require Import Bool.
From L3 Require lin3b1_jump lin3e93_sweep lin3v09_head lin3e212_merge.
Import lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3v09_head lin3e212_merge lin3e772_index lin3e774_residue lin3f01_enter lin3xd9_head
 lin3xd9_step.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The trail of a plan whose head merges fully with train A, one landing down. The definitions follow lin3xe0_trail. *)
Section HeadMerged.
Variable ka : nat.
Notation A := (2 ^ pK ka).
Notation Y := (Yq ka).
Notation p := (pK ka).
End HeadMerged.
Local Open Scope nat_scope.
(* The series behind a merged head. The base case has no object at all (the head is in the right side); the step is that of lin3v21_tight. *)

