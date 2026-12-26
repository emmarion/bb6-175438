From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e205_turn lin3e38_lvk lin3e36_resK lin3e213_train lin3e360_gap lin3e89_climb lin3e89_pop lin3e92_inv lin3e484_both lin3e484_pre lin3e9_unit lin3s3_fdesc lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem join_pair ka i a nn l r :
 6<=ka -> S i<=i0K ka -> i+2=i0K ka+a -> fitsK ka nn -> a+2<=nn ->
 input ka (i+2) (Z.to_nat (amount ka i)) l r -[tm]->+
 before_child ka (i+2) l r.
Proof.
 intros K J Eq F A. assert (H:3<=ka) by lia.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & B & T).
 pose proof (fee_rem ka i K J) as E.
 assert (I:2<=i+2<=2*ka) by (unfold i0K in J;pose proof (Nat.Div0.mul_div_le ka 2);lia).
 pose proof (proj2 (rem_amount ka (i+2) K I)) as (R & _).
 rewrite Eq in E,R |- *.
 change (15*remT ka (i0K ka+a) 2=
    15*(amount ka i-2-roomK ka a)-bA15 ka a)%Z in E.
 pose proof (proj2 (pre_amount ka i H J)) as L.
 pose proof (four_pos (S (baseE ka))).
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (S (baseE ka)) ltac:(unfold baseE;lia)) as M.
 rewrite <-p4_eq in M.
 set (v:=Z.to_nat (amount ka i)).
 assert (D:(3<=v /\ Z.of_nat v=amount ka i)%nat) by (unfold v;lia).
 set (b:=bOf (S (PK ka)) s).
 set (g:=(N.to_nat b+Z.to_nat (remT ka (i0K ka+a) 2))%nat).
 assert (G:(Z.of_nat (v-2)=Z.of_nat g+roomK ka a)%Z) by (unfold g,b;lia).
 pose proof (pop_arr ka nn a l [2;v] [Tp] r (v-2) g (mk6 *> r) H F A
   ltac:(repeat constructor;lia) eq_refl (peel _ _ (proj1 D)) G) as Path.
 rewrite Es,En in Path.
 replace (2*P0K ka+3) with (S (PK ka)) in Path by (unfold PK;lia).
 replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in Path by lia.
 replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) in Path by lia.
 pose proof (flevel_bOf (S (PK ka)) s (N.of_nat g) ltac:(unfold PK;lia)
    ltac:(unfold g,b;lia)) as Step.
 pose proof (proj2 (flevel_spec (S (PK ka)) t1 s (N.of_nat g) b l (N.to_nat n) (mk6 *> r)
   (or_intror eq_refl) ltac:(unfold PK;lia) W Step)) as Run.
 replace (S (PK ka)-1) with (PK ka) in Run by lia.
 rewrite Nat2N.id in Run. eapply progress_evstep_trans;[exact Path|].
 unfold before_child. rewrite (aligned_amount ka a nn H F A),<-T.
 replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
 replace (N.to_nat (N.of_nat g-b)) with (Z.to_nat (remT ka (i0K ka+a) 2)) in Run
   by (unfold g;lia).
 exact Run.
Qed.
