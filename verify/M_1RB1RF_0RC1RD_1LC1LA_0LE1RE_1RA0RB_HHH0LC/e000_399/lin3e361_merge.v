From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3b1_jump lin3e82_word lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e190_merge lin3c3_marker lin3e38_lvk lin3e82_tok lin3e51_sweepv lin3e116_abs lin3e197_span lin3e216_room lin3e213_train lin3e361_train lin3e361_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition trainBill q g := 2+cl K1 [0] (W0 q)+g+(tlenN (dtsN (S q))+15).
Definition near q g l b r :=
 cfgR l 2 (lin3k_phi.enc (phiO q (2*Lp q-2)))
 (tc t1 *> [S0]^^g *> mk6 *> lin3e197_span.behind (S q) b r).
Definition long_space q b := (16*p4 (sizeE q)<=Z.of_nat b)%Z.
Lemma exit_scale q g : short_space q g ->
 let s:=sizeE q in let z:=p4 (S q) in
 (z+12*Z.of_nat s<=valueE q g<=2*p4 s /\ z<=p4 s)%Z.
Proof.
 intro F. intros s z.
 pose proof (four_pos (S q)).
 pose proof (proj2 (train_end q g (Z.to_N z) F ltac:(unfold z;lia))) as V.
 pose proof (compare_p4 (S q) (tailSize q) ltac:(unfold tailSize;lia)).
 pose proof (compare_p4 (tailSize q) s ltac:(unfold s,sizeE;lia)).
 pose proof (lin3e38_lvk.p4_lin (S q) ltac:(destruct F;lia)) as M. rewrite <-p4_eq in M.
 unfold z,s,sizeE,tailSize in *. lia.
Qed.
Theorem merge_paid q g b l r : short_space q g -> long_space q b ->
 exists X n h, data KE [] (sizeE q) (valueE q g-Z.of_nat b)%Z (trainBill q g+b) X n h /\
 near q g l b r -[tm]->* packet KE [] X l n h r.
Proof.
 intros F D. pose proof (exit_scale q g F) as ((L & U) & A).
 pose proof (four_pos (S q)). set (z:=Z.to_nat (p4 (S q))).
 assert (Zb:Z.of_nat z=p4 (S q)) by (unfold z;lia).
 assert (G:z+12*sizeE q<=b) by (unfold long_space in D;lia).
 pose proof (proj1 (train_end _ _ (N.of_nat z) F ltac:(lia))) as T.
 destruct (W0_facts q ltac:(destruct F;lia)) as (_ & L0 & NE & Eq & _).
 assert (P:Rep (K1,[0],q,headI q g) (W0 q) (N.of_nat g)).
 { split;[exact NE|]. split;[exact L0|]. split;[reflexivity|]. unfold Eh,headI. cbn [hv]. lia. }
 destruct (vobjXC_ok _ (OA (dtsN (S q)) (N.of_nat z)) _ T _ _ P l 2 ([S0]^^(b-z) *> r))
  as (X & N & n & (NX & LX & HX & V) & Run & Cost).
 cbn [clS olen1] in Cost. rewrite !Nat2N.id in Cost.
 exists X,n,(N.to_nat N+(b-z)). split.
 - unfold Eh in V. change (hv []) with 0%Z in V.
   split;[exact NX|]. split;[exact HX|]. split;[exact LX|].
   split;[split;rewrite LX;lia|]. split;[lia|unfold full,trainBill;lia].
 - unfold near,lin3e197_span.behind. rewrite Eq. replace (S q-1) with q by lia.
   rewrite dts_train by (destruct F;lia).
   cbn [objsV] in Run. rewrite !Nat2N.id,dtsN_S in Run.
   cbn [List.map trainR] in Run. rewrite lin3e0_fastphi.LpF_eq,LpN_eq in Run.
   replace (N.to_nat (6*N.of_nat (Lp q))) with (6*Lp q) in Run by lia.
   replace b with (z+(b-z)) at 1 by lia. unfold packet. rewrite !zsplit. exact Run.
Qed.
