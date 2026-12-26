From L3 Require lin3e0_fastphi lin3e20_zone lin3e255_clock lin3e255_tick lin3e257_budget lin3e257_div lin3e257_gate lin3e257_link lin3e258_forecast lin3e261_pay lin3e273_level lin3e273_local lin3e27_law lin3e30_carry lin3e30_e2c lin3e34_tr lin3e35_cst lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e255_clock lin3e255_tick lin3e257_gate lin3e257_budget lin3e257_link lin3e258_forecast lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e257_div lin3e30_e2c lin3e35_cst lin3e273_level lin3e30_carry lin3e273_local.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition acts d ds r s t out :=
 TowD (d::ds) -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 TInv (d::ds) out /\
 (exists z t', out=z::t' /\ match rsOf z with []=>True | x::_=>x=r end) /\
 forall X, AscV (dP d) (Z.of_N X) r (zoneT (d::ds) (s::t) []) X (zoneT (d::ds) out []).
Lemma tick_acts d ds r s t out :
 tick (d::ds) r (s::t) out -> acts d ds r s t out.
Proof.
 intros B D H F. destruct (after_tick _ _ _ _ _ _ D H F B) as [I0 J].
 split;[exact I0|]. split;[exact J|]. intro X.
 exact (proj1 (upT_ok closedTop (d::ds) _ D eq_refl ltac:(intros;discriminate)
    _ _ _ _ _ _ _ (token_independent _ _ _ _ _ _ X B) H F)).
Qed.
Definition above d r v z z' :=
 AscV (Pnx (dP d)) (payment d r v) (forecast d r v) z
   (Z.to_N (payment d r v)) z'.
Local Opaque outR token bill lin3e9_unit.KR lin3e230_cost.thirdGap lin3e229_hit.hitValue.
Theorem paid_row d r rs G g gf z z' :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in let P:=dP d in
 let post:=retained d r rs v in
 LvD d -> InvLd d s -> Firstd d r rs -> payable d r v -> above d r v z z' ->
 InvLd d post /\
 (match rsOf post with []=>True|x::_=>x=r end) /\
 forall X, AscV P (Z.of_N X) r (lvOf P s::z) X (lvOf P post::z').
Proof.
 intros s v P post D H F B U.
 destruct (paid_room _ _ _ _ _ _ D H F B) as (C & E & (L & M & _) & A & R).
 fold P in E,L,M. fold s v in A,R.
 set (x:=outR d r (length rs)) in *.
 assert (K:G=(6*lin3e0_fastphi.LpF P)%N).
 { exact (GI_L6a P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) rs G g (Some gf) H). }
 subst G. rewrite E in L. destruct L as (Y & J & W).
 destruct (exact_fees P x g) as [EX EB].
 assert (V:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 assert (Act:forall X, AscV P X r (lvOf P s::z) (Z.to_N X) (lvOf P post::z') /\
    InvLd d post /\ match rsOf post with []=>True | a::_=>a=r end).
 { intro X.
   pose proof (carry_level (dcl d) P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d)
     (dent d) (dk0 d) (dD0 d) D X r rs g gf z (dkc d) (djc d) (dkk d)
     (Z.to_N (payment d r v)) z' H F C) as T.
   cbv zeta in T.
   change (last (newL P r rs) 0=x) in E. rewrite E in T.
   exact (T Y J W M V (payment d r v) (bill P x g/15) EX EB U R). }
 split;[exact (proj1 (proj2 (Act 0)))|]. split;[exact (proj2 (proj2 (Act 0)))|].
 intro X. pose proof (proj1 (Act (Z.of_N X))) as T. rewrite N2Z.id in T. exact T.
Qed.
