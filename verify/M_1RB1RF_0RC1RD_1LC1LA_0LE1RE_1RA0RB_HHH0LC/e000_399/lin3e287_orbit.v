From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e257_forget lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e258_scale lin3e263_scheme lin3e263_rule lin3e273_local lin3e257_jump lin3e287_single.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma affine_zero d r : LvD d -> affineAt d r 0=r.
Proof.
 intro D. exact (eq_sym (balance_index d r (stub 0 0) 0 (proj1 (proj2 D)))).
Qed.
Lemma affine_next_i d r i : LvD d -> affineAt d r (S i)=scaleR d (affineAt d r i).
Proof.
 intro D. rewrite <-(balance_index d r (stub 0 0) (S i) (proj1 (proj2 D))),
    <-(balance_index d r (stub 0 0) i (proj1 (proj2 D))). reflexivity.
Qed.
Lemma quarter_date Q i :
 clockAt Q=0 -> clockAt (Q+i)=i mod 4.
Proof.
 unfold clockAt. intro C. rewrite Nat.add_mod by lia. rewrite C,Nat.add_0_l,Nat.mod_mod by lia. reflexivity.
Qed.
Lemma quarter_next e u Q i :
 LvD e -> clockAt Q=0 ->
 affineAt e u (S i/4)=
  if fullAt (Q+i) then scaleR e (affineAt e u (i/4)) else affineAt e u (i/4).
Proof.
 intros D C. unfold fullAt. rewrite quarter_date by exact C.
 pose proof (Nat.div_mod i 4 ltac:(lia)) as E.
 pose proof (Nat.mod_upper_bound i 4 ltac:(lia)) as B.
 destruct (Nat.eqb_spec (i mod 4) 3).
 - replace (S i/4) with (S (i/4));[exact (affine_next_i _ _ _ D)|].
   replace (S i) with (S (i/4)*4) by lia. rewrite Nat.div_mul by lia. reflexivity.
 - replace (S i) with (S (i mod 4)+i/4*4) by lia.
   rewrite Nat.div_add by lia. rewrite Nat.div_small by lia. reflexivity.
Qed.
Definition row_paid d r v q :=
 forall i,i<q -> let x:=atR d i (r,v) in payable d (fst x) (snd x).
Local Opaque localNext betweenD scaleR payable.
Theorem orbit d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> row_paid d r (brief s) q ->
 let x:=atR d q (r,brief s) in
 exists t, InvLd d t /\ Firstd d (fst x) (rsOf t) /\
 betweenD d e t (affineAt e u (q/4)) /\ dated mode (Q+q) (brief t) /\
 brief t=snd x.
Proof.
 intros D V K J H F B A C. induction q as [|q IH];intro G.
 - exists s. rewrite Nat.add_0_r. change (0/4) with 0. rewrite affine_zero by exact V.
   exact (conj H (conj F (conj B (conj A eq_refl)))).
 - destruct (IH (fun i L=>G i ltac:(lia))) as (t & T & R & U & Y & E).
   pose proof (G q (le_n _)) as P. cbv zeta in P. rewrite <-E in P.
   destruct (single_row _ _ _ _ _ _ _ D K J T R U Y P)
       as (_ & post & T1 & R1 & U1 & M).
   exists post. rewrite (quarter_next e u Q q V C). split;[exact T1|].
   split;[exact R1|]. split;[exact U1|]. rewrite M,E.
   split;[|reflexivity]. replace (Q+S q) with (Q+q+1) by lia.
   rewrite E in Y. apply dated_step. exact Y.
Qed.
