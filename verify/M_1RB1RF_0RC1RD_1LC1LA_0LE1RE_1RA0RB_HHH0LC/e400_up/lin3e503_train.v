From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e17_abs lin3e17_val lin3e0_fastphi lin3e503_abs lin3e503_last.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint train_number p q hb T :=
 match p with
 | O => False
 | S m => match m with
          | O => last_number q hb T
          | S _ => (normal q T \/ alternate q T) /\
                    train_number m (S q) hb (4*T-2*4^Z.of_nat (S m))%Z
          end
 end.
Lemma next_balance m T : (1<=m)%nat ->
 (4*T-8-Z.of_N (6*LpN m-4-2)=4*T-2*4^Z.of_nat (S m))%Z /\ 6<=6*LpN m-4.
Proof.
 intro M. pose proof (pow4_Lp m) as A.
 assert (L:5<=LpN m) by (destruct m;[lia|rewrite LpN_S;pose proof (LpN_pos m);lia]).
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_pow,nat_N_Z in A.
 change (Z.of_N 4) with 4%Z in A. lia.
Qed.
Lemma train_iff p : (1<=p)%nat -> forall q hb E w G, (2<=q)%nat ->
 ((exists v,absF q E w G (dtsN p)=Some (v,2) /\ finished hb v) <->
  6<=G /\ train_number p q hb (E-Z.of_N (G-2))%Z).
Proof.
 induction p as [|m IH];[lia|].
 intros _ q hb E w G H.
 change (dtsN (S m)) with (6*LpF m::dtsN m). rewrite LpF_eq.
 cbn [absF]. pose proof (LpN_pos m) as L.
 assert (D:6<=G \/ ~6<=G) by lia. destruct D as [A|A].
 2:{ rewrite (proj2 (N.leb_gt 6 G) ltac:(lia)). split;[intros (v & F & _);discriminate|tauto]. }
 rewrite (proj2 (N.leb_le _ _) A),(proj2 (N.leb_le 4 (6*LpN m)) ltac:(lia)).
 rewrite andb_true_l. set (T:=(E-Z.of_N (G-2))%Z).
 destruct m as [|m].
 - change (6*LpN 0-4) with 2. change (train_number 1 q hb T) with (last_number q hb T).
   rewrite <-(last_exact q hb T H). destruct (landF q T) as [u|].
   + cbn [dtsN absF]. split.
     * intros (v & F & B). injection F as <-. split;[exact A|exists u;auto].
     * intros (_ & v & F & B). injection F as <-. exists u;auto.
   + split;[intros (v & F & _)|intros (_ & v & F & _)];discriminate.
 - specialize (IH ltac:(lia) (S q) hb (4*T-8)%Z).
   change (train_number (S (S m)) q hb T) with
    ((normal q T \/ alternate q T) /\ train_number (S m) (S q) hb (4*T-2*4^Z.of_nat (S (S m)))%Z).
   rewrite <-(absorb_exact q T H).
   destruct (landF q T) as [u|].
   + specialize (IH u (6*LpN (S m)-4) ltac:(lia)).
     destruct (next_balance (S m) T ltac:(lia)) as (B & C).
     rewrite B in IH. rewrite IH. assert (U:exists w,Some u=Some w) by (exists u;reflexivity). tauto.
   + split;[intros (v & F & _)|intros (_ & (v & F) & _)];discriminate.
Qed.
