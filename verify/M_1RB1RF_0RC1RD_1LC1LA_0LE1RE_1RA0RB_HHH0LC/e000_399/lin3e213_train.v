From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e51_wake lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3e93_sweep lin3e82_word lin3e17_any lin3e107_cfold lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e213_contact.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition gap p := 6*Lp p.
Definition reserve q p d :=
 1<=q /\ (p4 p+16*Z.of_nat q+24<=value q d)%Z.
Definition advance q p d := updated q d (gap p).
Lemma fourS p : p4 (S p)=(4*p4 p)%Z.
Proof. rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma four_pos p : (0 < p4 p)%Z.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma gapZ p : Z.of_nat (gap p)=(2*p4 (S p)-2)%Z.
Proof. unfold gap. rewrite p4_Lp. lia. Qed.
Lemma next_value q p d :
 value (S q) (advance q p d) = (4*value q d+6-2*p4 (S p))%Z.
Proof. unfold advance,updated,value. rewrite gapZ. ring. Qed.
Lemma next_residue q p d : bres (value (S q) (advance q p d)) = 2.
Proof.
 rewrite next_value,p4_eq. apply bres2.
 replace (4*value q d+6-2*4^Z.of_nat (S p))%Z with
   (4*value q d+4-(2*4^Z.of_nat (S p)-2))%Z by ring.
 apply bres_step.
Qed.
Lemma reserve_step q p d : reserve q (S p) d -> reserve (S q) p (advance q p d).
Proof.
 intros (Q & H). split;[lia|]. rewrite next_value. rewrite fourS in *.
 pose proof (four_pos p). lia.
Qed.
Lemma can_cross q p d : reserve q (S p) d -> 28*q+36<=gap p ->
 guard q d (gap p).
Proof.
 intros (Q & H) G. pose proof (four_pos (S p)).
 unfold guard. pose proof (gapZ p). lia.
Qed.
Definition PairInv q p d B l r c :=
 reserve q p d /\ ready q d B /\ c=point q d B l (trainR (dts p) r).
Theorem pair_marker q p d B l r c :
 PairInv q (S p) d B l r c -> 28*q+36<=gap p ->
 exists c', c -[tm]->* c' /\
 PairInv (S q) p (advance q p d) (carry B (gap p)) l r c'.
Proof.
 intros (H & (A & _ & E) & ->) G.
 destruct (cross_mark _ _ _ (counter q d B) _ _ l (trainR (dts p) r)
  A (can_cross q p d H G)) as (K & R).
 rewrite E in R,K. eexists. split;[exact R|].
 exact (conj (reserve_step q p d H) (conj K eq_refl)).
Qed.
Lemma small_step q p d : reserve q (S p) d -> bres (value q d)=2 ->
 vmk (KE,[],q,value q d) (6*lin3e0_fastphi.LpF p) =
 Some (KE,[],S q,value (S q) (advance q p d)).
Proof.
 intros (Q & H) R. unfold vmk. rewrite R, next_value,sixLz,<-p4_eq.
 assert (A:(0<=lval [] q (value q d))%Z).
 { unfold lval. change (hv []) with 0%Z. pose proof (four_pos (S p)). lia. }
 rewrite (proj2 (Z.leb_le _ _) A). f_equal. f_equal. ring.
Qed.
Lemma through_small p : forall q d, reserve q p d -> bres (value q d)=2 ->
 vtrain (KE,[],q,value q d) (dtsN p) =
 Some (KE,[],p+q,trv p (value q d)) /\
 bres (trv p (value q d))=2 /\
 (p4 0+16*Z.of_nat (p+q)+24<=trv p (value q d))%Z.
Proof.
 induction p as [|p IH];intros q d H R.
 - cbn [dtsN vtrain trv Nat.add]. exact (conj eq_refl (conj R (proj2 H))).
 - specialize (IH _ _ (reserve_step q p d H) (next_residue q p d)).
   rewrite next_value,p4_eq in IH. replace (S p+q) with (p+S q) by lia.
   rewrite dtsN_S. cbn [vtrain trv]. rewrite (small_step q p d H R),next_value,p4_eq.
   exact IH.
Qed.
Definition trainMass p := tlenN (dtsN p).
Lemma trainMassS p : trainMass (S p) = 6+gap p+trainMass p.
Proof.
 unfold trainMass,gap. rewrite dtsN_S. cbn [tlenN].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
Definition trainOut q p d := trv p (value q d).
Definition tailState q p d B l r c :=
 let V:=trainOut q p d in let z:=p+q in
 bres V=2 /\ (p4 0+16*Z.of_nat z+24<=V)%Z /\
 exists X n, length X=z /\ Ew X=(V+2)%Z /\
  n+cl KE [] X+2=B+trainMass p /\
  c=cfgK KE [] X l n ([S0]^^2 *> r).
Theorem remainder q p d B l r c :
 PairInv q p d B l r c -> bres (value q d)=2 ->
 exists c', c -[tm]->* c' /\ tailState q p d B l r c'.
Proof.
 intros (H & (A & _ & E) & ->) Z2.
 destruct (expose q _ _ _ (proj1 H) A) as (W & M & C & R).
 destruct (through_small p q d H Z2) as (T & Y & U).
 destruct (vtrainC_ok _ _ _ T _ _ M l (counter q d B) r) as
   (W1 & G1 & n1 & M1 & P & L).
 set (V:=trv p (value q d)) in *.
 assert (J:(lval [] (p+q) V=V+2)%Z).
 { unfold lval. rewrite Y. change (hv []) with 0%Z. lia. }
 destruct (landingC _ _ _ _ _ _ M1 ltac:(pose proof (four_pos 0);lia))
   as (X & _ & LX & _ & EX & Reach).
 destruct (Reach l n1 r) as (n2 & P2 & L2).
 rewrite Y in P2,L2. rewrite J in EX.
 cbn [clS] in L. rewrite C,Nat2N.id in L.
 unfold mass in E. rewrite dts_dtsN,Nat2N.id in P.
 unfold point. rewrite R. eexists. split;[eapply evstep_trans;[exact P|exact P2]|].
 split;[exact Y|]. split;[exact U|]. exists X,n2.
 split;[exact LX|]. split;[exact EX|]. split;[unfold trainMass;lia|reflexivity].
Qed.
Theorem across_train q p d B l r c :
 PairInv q (S p) d B l r c -> 28*q+36<=gap p ->
 exists mid last, c -[tm]->* mid /\
 PairInv (S q) p (advance q p d) (carry B (gap p)) l r mid /\
 mid -[tm]->* last /\ tailState q (S p) d B l r last.
Proof.
 intros H G. destruct (pair_marker _ _ _ _ _ _ _ H G) as (mid & P & I).
 destruct (remainder _ _ _ _ _ _ _ I (next_residue q p d)) as (last & R & Y).
 exists mid,last. split;[exact P|]. split;[exact I|]. split;[exact R|].
 unfold tailState,trainOut in Y |- *. cbv zeta in Y |- *.
 replace (S p+q) with (p+S q) by lia. cbn [trv].
 rewrite next_value,p4_eq in Y.
 rewrite trainMassS, (Nat.add_assoc B (6+gap p) (trainMass p)). exact Y.
Qed.
Lemma mass_formula p :
 (3*Z.of_nat (trainMass p)=8*(p4 p-1)+12*Z.of_nat p)%Z.
Proof.
 induction p as [|p IH];[reflexivity|].
 rewrite trainMassS,fourS. pose proof (gapZ p) as G. rewrite fourS in G. lia.
Qed.
Lemma trv_formula p : forall I,
 (15*trv p I=15*p4 p*(I+2)-8*p4 p*p4 p-22)%Z.
Proof.
 induction p as [|p IH];intro I.
 - change (15*I=15*1*(I+2)-8*1*1-22)%Z. ring.
 - cbn [trv]. rewrite IH, <- p4_eq, fourS. ring.
Qed.
