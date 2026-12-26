From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last_index (rs:list Z) : forall a, nth (length rs) (a::rs) 0=last (a::rs) 0.
Proof. induction rs; intro a0; [reflexivity|exact (IHrs a)]. Qed.
Lemma geo_last lam kap r rs :
 GeoL lam kap (r::rs) ->
 lam ^ Z.of_nat (length rs) * vL lam kap (last (r::rs) 0)
 = muL lam ^ Z.of_nat (length rs) * vL lam kap r.
Proof.
 intro H. rewrite <-last_index. apply geoL_nth; [exact H|lia].
Qed.
Lemma last_rises lam kap r s rs ss :
 2<=lam -> s=lam*r+kap -> 0<=vL lam kap r ->
 GeoL lam kap (r::rs) -> GeoL lam kap (s::ss) ->
 (length ss=length rs \/ length ss=S (length rs)) ->
 last (r::rs) 0 <= last (s::ss) 0.
Proof.
 intros L A V H T E. apply (vL_mono lam L kap).
 pose proof (geo_last _ _ _ _ H) as B. pose proof (geo_last _ _ _ _ T) as C.
 apply (vL_aff lam L) in A. rewrite A in C.
 assert (U:2<=muL lam) by (unfold muL;lia).
 apply (Z.mul_le_mono_pos_l _ _ (lam^Z.of_nat (length ss)) ltac:(apply Z.pow_pos_nonneg;lia)).
 rewrite C. destruct E as [E|E];rewrite E.
 - rewrite B. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|nia].
 - rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
   rewrite <-Z.mul_assoc,B.
   replace (muL lam * muL lam ^ Z.of_nat (length rs) * (lam * vL lam kap r))
    with (lam * (muL lam ^ Z.of_nat (length rs) * (muL lam * vL lam kap r))) by ring.
   apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|nia].
Qed.
