From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_gate lin3e259_index lin3e263_age lin3e263_rule lin3e283_age lin3e285_index.
Import ListNotations.
From L3 Require Import lin3e289_lower lin3e313_peel.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint internal n z Q :=
 match n with
 | 0 => fullAt Q=false
 | S k => fullAt Q=true -> lost z<=Q/4 /\ internal k (over z) (age z Q)
 end.
Theorem before_end n z Q q :
 lin3e289_lower.synced n z Q (S q) -> internal n z (Q+q).
Proof.
 revert z Q q. induction n as [|n IH];intros z Q q Y.
 - cbn [lin3e289_lower.synced] in Y. cbn [internal]. unfold fullAt. apply Nat.eqb_neq.
   unfold clockAt in *. rewrite Nat.add_mod by lia.
   rewrite (Nat.mod_small q 4) by lia. rewrite Nat.mod_small by lia. lia.
 - destruct Y as [R Y]. cbn [internal]. unfold fullAt. rewrite Nat.eqb_eq. intro H.
   pose proof (Nat.div_mod q 4 ltac:(lia)) as D.
   pose proof (Nat.mod_upper_bound q 4 ltac:(lia)) as B.
   assert (M:q mod 4=3).
   { pose proof (clock_position Q (q/4) (q mod 4) (proj1 R) B) as C.
     rewrite <-D,H in C. symmetry. exact C. }
   assert (E:q=4*(q/4)+3) by lia.
   split.
   + eapply Nat.le_trans;[exact (proj2 R)|]. apply Nat.div_le_mono;lia.
   + rewrite E at 1. rewrite upper_position by exact R.
     apply IH. replace (S q/4) with (S (q/4)) in Y;[exact Y|].
     replace (S q) with (S (q/4)*4) at 1 by lia. rewrite Nat.div_mul by lia. reflexivity.
Qed.
Definition small_here d z Q r :=
 (outR d r (countAt (source z) Q) <=? dM d)%Z.
Fixpoint reject_height n (D:nat->ldat) z Q r :=
 match n with
 | O => O
 | S k => if small_here (D 0) z Q r then
    S (reject_height k (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r))
    else O
 end.
Lemma small_iff d z Q r : small_here d z Q r=true <-> due_here d z Q r.
Proof. exact (Z.leb_le _ _). Qed.
