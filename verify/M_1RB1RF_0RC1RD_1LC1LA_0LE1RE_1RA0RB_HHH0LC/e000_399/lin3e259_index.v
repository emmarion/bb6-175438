From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e257_forget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition markerAt A Q := A-2+(Q+1)/2.
Definition clockAt Q := Q mod 4.
Lemma count_up Q q :
 Q/4+(clockAt Q+q)/4=(Q+q)/4.
Proof.
 unfold clockAt. rewrite Nat.add_comm.
 rewrite <-(Nat.div_add (Q mod 4+q) (Q/4) 4) by lia.
 f_equal. pose proof (Nat.div_mod Q 4 ltac:(lia)). lia.
Qed.
Lemma marker_add A Q q :
 markerAt A Q+added (clockAt Q) q=markerAt A (Q+q).
Proof.
 unfold markerAt,added,clockAt.
 replace (Q mod 4 mod 2) with (Q mod 2).
 2:{ symmetry.
     pose proof (Nat.div_mod Q 4 ltac:(lia)) as H.
     replace Q with (Q mod 4+(2*(Q/4))*2) at 2 by lia.
     rewrite Nat.mod_add by lia. reflexivity. }
 pose proof (Nat.div_mod Q 2 ltac:(lia)) as E.
 pose proof (Nat.mod_upper_bound Q 2 ltac:(lia)) as U.
 replace (Q+1) with ((Q mod 2+1)+Q/2*2) by lia.
 replace (Q+q+1) with ((q+(1-Q mod 2))+(Q/2+Q mod 2)*2) by lia.
 rewrite !Nat.div_add by lia.
 destruct (Q mod 2) as [|[|p]];[change ((0+1)/2) with 0|change ((1+1)/2) with 1|];lia.
Qed.
Lemma clock_add Q q : (clockAt Q+q) mod 4=clockAt (Q+q).
Proof. unfold clockAt. apply Nat.add_mod_idemp_l. lia. Qed.
