From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_gate lin3e257_peak lin3e257_forget lin3e257_jump lin3e258_scale lin3e289_part lin3e391_top lin3e229_window lin3e9_inv lin3e391_narrow lin3e261_birth lin3e288_class lin3e271_full lin3e421_seed lin3e288_lifts lin3e424_gate lin3e424_lifts lin3e425_visits lin3e229_hit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma apply_ad d Y :
 djc d=S (dh d) -> 0<=Y -> ad_gates d -> Y mod mZ (dh d)=baseY d ->
 adGate (2*S (dP d)+2) (dkc d) (djc d) 0
   (Z.to_N Y mod 4^N.of_nat (S (djc d)))=true.
Proof.
 intros J P L E.
 assert (A:(Z.to_N Y mod 4^N.of_nat (S (dh d))=Z.to_N (baseY d))%N).
 { rewrite <-E. unfold mZ. rewrite Z2N.inj_mod by lia.
   rewrite Z2N.inj_pow by lia. replace (Z.to_N (Z.of_nat (S (dh d)))) with (N.of_nat (S (dh d))) by lia. reflexivity. }
 destruct (lift_digit (4^N.of_nat (S (dh d)))%N (Z.to_N Y) _ ltac:(apply N.neq_0_lt_0;apply N.pow_nonzero;lia) A)
   as (a & H & B).
 replace (S (djc d)) with (S (S (dh d))) by congruence.
 rewrite Nat2N.inj_succ,N.pow_succ_r,B by lia. exact (L a H).
Qed.
Definition accepts d (x:Z) (v:fields) :=
 match v with
 | (j,_,Some g,Some _) =>
   let Y:=hitValue (dP d) (outR d x j) (Z.of_N g) in
   adGate (2*S (dP d)+2) (dkc d) (djc d) 0 (Z.to_N Y mod 4^N.of_nat (S (djc d)))=true
 | _=>False
 end.
Definition accepts_train d b c t :=
 let Y:=hitValue (dP d) t (Z.of_N (train_cost (dP d) b c)) in
 adGate (2*S (dP d)+2) (dkc d) (djc d) 0 (Z.to_N Y mod 4^N.of_nat (S (djc d)))=true.
Lemma accepts_at d r u :
 let f:=fun i=>sizeTest d (atR d i (r,born_fields d u)) in
 let z:=jumpR d r (born_fields d u) 2 in
 accepts d (fst z) (snd z)=accepts_train d (f 0%nat) (f 1%nat) (f 2%nat).
Proof.
 unfold jumpR. change (2 <? 6)%nat with true.
 cbv beta iota zeta delta [atR Nat.iter sizeTest moveR fst snd markers born_fields seedRow brief localNext accepts accepts_train train_cost length].
 reflexivity.
Qed.
Local Opaque sizeTest outR hitValue train_cost.
Lemma before_full d r u i :
 LvD d -> fixedClass d -> top_budget d r (born_fields d u) 3 -> (i<=2)%nat ->
 valid_exit d (sizeTest d (atR d i (r,born_fields d u))).
Proof.
 intros D K (N & M & s & E & H & F) I.
 assert (Z0:phaseR (brief s)=1%nat) by (rewrite E;reflexivity).
 rewrite <-E in N,M |- *.
 pose proof (earlier _ _ _ _ D N M) as U.
 destruct (partial_orbit d s r i D K H F (fun j B=>U j ltac:(lia)) ltac:(lia))
   as (t & a & T & J & Eq).
 specialize (U i ltac:(lia)). rewrite Eq in U |- *. exact (valid_size _ _ _ D T J U).
Qed.
Theorem born_accepts d r u :
 let z:=jumpR d r (born_fields d u) 2 in
 LvD d -> fixedClass d -> regular d -> ad_gates d ->
 top_budget d r (born_fields d u) 3 -> accepts d (fst z) (snd z).
Proof.
 intros z D K (R & W & J) G T.
 unfold z. rewrite accepts_at.
 set (f:=fun i=>sizeTest d (atR d i (r,born_fields d u))).
 destruct (before_full d r u 0 D K T ltac:(lia)) as [B B0].
 destruct (before_full d r u 1 D K T ltac:(lia)) as [C C0].
 pose proof (born_tests d r u D T) as (A & _ & U & V & X & Y).
 fold f in B,B0,C,C0,A,U,V,X,Y.
 pose proof (narrow_value d _ _ _ D R (conj A X) U V Y) as [H _].
 unfold accepts_train. apply (apply_ad d _ J H G).
 rewrite (train_price d _ _ D A U), hit_closed by exact (proj1 R).
 exact (residueY d _ _ _ W B C).
Qed.
