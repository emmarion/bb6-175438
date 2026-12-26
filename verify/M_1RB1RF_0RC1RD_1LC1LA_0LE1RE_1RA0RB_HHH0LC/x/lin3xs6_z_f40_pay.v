(* lin3xs6_z_f40_pay: lin3f40_pay WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f40_pay. *)
From L3 Require lin3e56_memo lin3e72_ind lin3e84_seq.
From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require Import lin3f07_class lin3f07_parent lin3e714_reserve lin3xs6_z_e714_reserve lin3f10_guard lin3xs6_z_f10_guard lin3e121_ind lin3e121_c0 lin3e91_irr lin3e111_marg lin3e112_cls lin3f02_child lin3e101_hand lin3e22_fam lin3e17_val lin3e93_sweep lin3e136_fs lin3k_phi lin3e48_abse lin3b1_jump.
Import ListNotations.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f40_pay.
Local Open Scope Z_scope.
Theorem margin_gap r X k h q b st :
 rOK r -> 0<=X -> (15<=q)%nat -> lin3xs6_z_e714_reserve.margin r X k h q b st ->
 2*p4 (q-15)<=endGap st+4*Z.of_nat q+6+Z.of_nat (tlen (kT k)).
Proof. intros (R & _) HX Hq F. exact (lin3f40_pay.margin_gap 1073741824 X k h q b st ltac:(unfold lin3f10_guard.rOK;lia) HX Hq (lin3xs6_rel.marginF_cap r X k h q b st R F)). Qed.
Theorem margin_endOK r X k h q b st :
 rOK r -> 0<=X -> (32<=q)%nat -> lin3xs6_z_e714_reserve.margin r X k h q b st -> endOK st.
Proof. intros (R & _) HX Hq F. exact (lin3f40_pay.margin_endOK 1073741824 X k h q b st ltac:(unfold lin3f10_guard.rOK;lia) HX Hq (lin3xs6_rel.marginF_cap r X k h q b st R F)). Qed.
Theorem margin_pays m Fb t g R c (len:nat) st r X k h q b (res:nat) :
 Nat.even m=false -> atChild m Fb t g R c ->
 rOK r -> 0<=X -> lin3xs6_z_e714_reserve.margin r X k h q b st ->
 (3*qE m+24<=q)%nat -> (res+21<=q)%nat ->
 endOK st /\ costL m Fb<=ggR m Fb len st /\
 1024*p4 res<=ggR m Fb len st-costL m Fb.
Proof.
 intros Em HA Hr HX HM Hq Hres.
 pose proof (qE_pk m Em) as Eq.
 split;[exact (margin_endOK r X k h q b st Hr HX ltac:(lia) HM)|].
 pose proof (margin_gap r X k h q b st Hr HX ltac:(lia) HM) as HG.
 pose proof (costL_upper m Fb Em) as HC.
 pose proof (kEB_lower m Fb t g R c Em HA) as HK.
 pose proof (tlen_kT k) as HT.
 pose proof (Lp_p4a (qE m)) as L1. pose proof (Lp_p4b (qE m)) as L2.
 pose proof (p4_id (qE m)) as Hid.
 pose proof (p4_lin (q-15) ltac:(lia)) as HL.
 pose proof (p4_split (3*qE m+6+3) (q-15) ltac:(lia)) as S1. rewrite p4_sum in S1.
 pose proof (p4_split (qE m+4) (q-15) ltac:(lia)) as S2. rewrite p4_sum in S2.
 pose proof (p4_split (res+6) (q-15) ltac:(lia)) as S3. rewrite p4_sum in S3.
 rewrite (p4z 3) in S1. change (4^Z.of_nat 3) with 64 in S1.
 rewrite (p4z 4) in S2. change (4^Z.of_nat 4) with 256 in S2.
 rewrite (p4z 6) in S3. change (4^Z.of_nat 6) with 4096 in S3.
 pose proof (p4_gt (q-15-(3*qE m+6+3))) as G1.
 pose proof (p4_gt (q-15-(qE m+4))) as G2.
 pose proof (p4_gt (q-15-(res+6))) as G3.
 pose proof (p4_gt (3*qE m+6)) as G4. pose proof (p4_gt (qE m)) as G5. pose proof (p4_gt res) as G6.
 set (Y:=p4 (q-15)) in *. set (C:=p4 (3*qE m+6)) in *. set (E:=p4 (qE m)) in *. set (Rr:=p4 res) in *.
 assert (A1:64*C<=Y) by (clear -S1 G1 G4;nia).
 assert (A2:256*E<=Y) by (clear -S2 G2 G5;nia).
 assert (A3:4096*Rr<=Y) by (clear -S3 G3 G6;nia).
 clear S1 S2 S3 G1 G2 G3. unfold ggR. clearbody Y C E Rr. lia.
Qed.
