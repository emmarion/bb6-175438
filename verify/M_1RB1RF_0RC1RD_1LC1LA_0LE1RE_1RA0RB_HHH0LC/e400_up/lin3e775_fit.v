From L3 Require lin3e772_res lin3e772_stage lin3e774_land lin3e774_residue lin3e775_short.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e772_res lin3e772_stage lin3e774_land.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e775_short.
Local Open Scope Z_scope.
Lemma narrow_later p h x t n M Y m :
 good p h x -> (t+n=p)%nat -> (1<=t)%nat -> (h<=n)%nat -> (h<M<=S p+t)%nat ->
 8*scale n<=15*Y -> Y<scale (S M) ->
 1<=m -> Y+scale (S (S n))*m=scale t*x+2*scale (S n) ->
 complete h n M (Z.to_N Y).
Proof.
 intros (_ & X & D & _) E T L U B F I Eq.
 pose proof (scale_pos n) as Pos.
 assert (H:scale (S M)<=scale (S (S p+t))) by (unfold scale;apply Z.pow_le_mono_r;lia).
 assert (C:BorrowStage p (Z.to_N x) t n (S p+t) (Z.to_N Y) (Z.to_N m)).
 { destruct (pre_stage p x t n (S p+t) Y m E eq_refl X ltac:(lia) ltac:(lia) I Eq)
      as (R & A & J & V & Top).
   split;[exact E|]. split;[exact A|]. split;[exact J|]. split;[exact V|]. split;[|exact Top].
   apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. exact B. }
 refine (narrow_rest p h _ D (n-h) t n _ M _ _ ltac:(lia) T C U _).
 apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact F.
Qed.
Lemma narrow_first p h x M :
 good p h x -> (h<M<=S p)%nat ->
 8*scale p<=15*x -> x<scale (S M) -> complete h p M (Z.to_N x).
Proof.
 intros Good L Low Hi. pose proof Good as (D & X & R & _).
 pose proof R as (H & Size & _ & Mod & Ok & _).
 destruct p as [|p];[lia|].
 pose proof (scale_pos p).
 assert (B:8*scale p<=15*(4*x-2*scale (S p))) by (rewrite scaleS in Low |- *;lia).
 assert (F:4*x-2*scale (S p)<scale (S (S M))) by (rewrite (scaleS (S M)),(scaleS p);lia).
 assert (C:complete h p (S M) (Z.to_N (4*x-2*scale (S p)))).
 { refine (narrow_later (S p) h x 1 p (S M) _ 1 Good ltac:(lia) ltac:(lia) ltac:(lia)
     ltac:(lia) B F ltac:(lia) _). rewrite (scaleS (S p)). change (scale 1) with 4. lia. }
 assert (Y:(2*(4^N.of_nat (S p))<=4*Z.to_N x)%N).
 { apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. fold (scale (S p)).
   change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. rewrite (scaleS p) in *;lia. }
 assert (U:(Z.to_N x<(4^N.of_nat (S M)))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact Hi).
 replace (Z.to_N (4*x-2*scale (S p))) with (4*Z.to_N x-2*(4^N.of_nat (S p)))%N in C.
 2:{ apply N2Z.inj. rewrite N2Z.inj_sub by exact Y. rewrite !N2Z.inj_mul,p4_NZ,!Z2N.id by (try rewrite (scaleS p) in *;lia). reflexivity. }
 destruct p;[lia|]. split;[|exact (proj2 C)].
 exact (conj Mod (conj U (conj (short_word _ M _ (proj2 L) Ok) (conj Y (proj1 C))))).
Qed.
