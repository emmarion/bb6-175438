From L3 Require lin3e0_fastphi lin3e23_end.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e16_child.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e70_step lin3e72_run lin3e72_ind lin3e84_seq lin3e76_stop lin3e106_ev lin3e106_link lin3e69_lci lin3e72_join lin3e196_num lin3e65_const lin3e456_land lin3e206_toll lin3e197_dash lin3e91_chain lin3e22_chk lin3e35_kap lin3e123_chk lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma upper_tA m : Nat.odd m=true ->
 3*tAS m<=5*scale m^2.
Proof.
  intro Ho. set (b:=0%N). assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  pose proof (tA_mod4 (S m) (seqL m) Hm He HR _ HF) as M.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & V1 & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (LB:4*scale m^2+100*scale m<=3*tAzE (seqL m)<=5*scale m^2-100*scale m).
  { eapply sector;[exact A|exact P|exact L|lia|exact Z0|exact Z1| | |exact ET];lia. }
  rewrite (tAS_oddm m E).
  assert (0<scale m) by (unfold scale,lin3e16_child.FF;apply Z.pow_pos_nonneg;lia).
  lia.
Qed.
Lemma upper_ek p x : EvEK p x<=7936*16^Z.of_nat p.
Proof.
 unfold EvEK.
 match goal with |- context [Z.of_N ?a] =>
  assert (0<=480*4^Z.of_nat p*Z.of_N a) by
   (repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia) end.
 pose proof (Z.pow_nonneg 16 (Z.of_nat p) ltac:(lia)). lia.
Qed.
Definition ceiling m :=
 let p:=lp (seqL m) in let q:=lp (seqL (S m)) in let t:=P0K (S (S m)+2) in
 5*(4^(2*Z.of_nat p+6))^2+16*4^Z.of_nat q+178*aL (S (S m))+53+
 20*4^Z.of_nat t+7936*16^Z.of_nat q+6*Z.of_nat q+20+
 3*4^(2*Z.of_nat t+2).
Lemma lbound p : Z.of_N (LpN p)<=2*4^Z.of_nat p.
Proof.
 pose proof (lin3e123_chk.LpF_Z p) as E. rewrite lin3e0_fastphi.LpF_eq in E.
 pose proof (Z.pow_nonneg 4 (Z.of_nat p) ltac:(lia)). lia.
Qed.
Lemma upper_credit m : Nat.odd m=true -> credit m<=ceiling m.
Proof.
 intro H. pose proof (upper_tA m H) as A.
 pose proof (upper_ek (lp (seqL (S m))) (lin3e23_end.x0N (S (S m)+2))).
 pose proof (lbound (lp (seqL (S m)))). pose proof (lbound (P0K (S (S m)+2))).
 unfold credit,ceiling,thrD,cFS,LN_,wide. rewrite roomNeed_eq,p4_eq.
 unfold scale,lin3e16_child.FF in A.
 replace (Z.of_nat (2*lp (seqL m)+4+2)) with (2*Z.of_nat (lp (seqL m))+6) in A by lia.
 replace (Z.of_nat (S (2*P0K (S (S m)+2)+1))) with (2*Z.of_nat (P0K (S (S m)+2))+2) by lia.
 pose proof (Z.pow_nonneg (4^(2*Z.of_nat (lp (seqL m))+6)) 2
   (Z.pow_nonneg 4 _ ltac:(lia))). lia.
Qed.
