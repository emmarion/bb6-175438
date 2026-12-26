From L3 Require lin3e0_fastphi lin3e229_hit lin3e257_budget lin3e257_div lin3e257_exit lin3e257_gate lin3e261_pay lin3e273_row lin3e274_return lin3e27_law lin3e288_class lin3e30_carry lin3e30_e2c lin3e34_tr lin3e35_cst lin3e38_up lin3e391_narrow lin3e41_tow lin3e425_enter lin3e42_fast lin3e431_level lin3e431_merge lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_exit lin3e257_gate lin3e257_budget lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e257_div lin3e229_hit lin3e30_e2c lin3e35_cst lin3e30_carry lin3e273_row lin3e274_return lin3e288_class lin3e425_enter lin3e42_fast lin3e431_merge lin3e431_level lin3e391_narrow lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque outR token bill lin3e9_unit.KR lin3e230_cost.thirdGap hitValue.
Theorem alternative_row d r rs G g gf z z' :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in let P:=dP d in
 let post:=retained d r rs v in
 LvD d -> InvLd d s -> Firstd d r rs -> RegA P -> narrow d r v -> allowed d r v -> above d r v z z' ->
 InvLd d post /\
 (match rsOf post with []=>True|x::_=>x=r end) /\
 forall X, AscV P (Z.of_N X) r (lvOf P s::z) X (lvOf P post::z').
Proof.
 intros s v P post D H F Reg Slim B U.
 pose proof (proj2 (scalar_room d s r D H F) (proj1 B)) as C.
 pose proof (scalar_exit d s r D H F) as E.
 pose proof (proj1 (proj2 (valid_size d s r D H F (proj1 B)))) as N.
 destruct B as (_ & Y & M & W).
 assert (J:2*hitValue P (outR d r (length rs)) (Z.of_N g)<=5*4^Z.of_nat (2*S P+2)).
 { change (slim P (outR d r (length rs)) g) in Slim.
   unfold slim in Slim. rewrite p4_eq in Slim. lia. }
 pose proof (return_reserve P (dM d) (outR d r (length rs)) g Reg
    (max_width d D) N J) as Pay.
 change (2<=payment d r v /\ B0of P (dM d)<=payment d r v-2) in Pay.
 assert (R:B0of P (dM d)<=Z.of_N (Z.to_N (payment d r v)-2)) by lia.
 set (x:=outR d r (length rs)) in *.
 assert (K:G=(6*lin3e0_fastphi.LpF P)%N).
 { exact (GI_L6a P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) rs G g (Some gf) H). }
 subst G.
 destruct (exact_fees P x g) as [EX EB].
 assert (V:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 assert (Act:forall X, AscV P X r (lvOf P s::z) (Z.to_N X) (lvOf P post::z') /\
    InvLd d post /\ match rsOf post with []=>True | a::_=>a=r end).
 { intro X.
   pose proof (carry_level_by_result (dcl d) P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d)
     (dent d) (dk0 d) (dD0 d) D X r rs g gf z
     (Z.to_N (payment d r v)) z' H F C) as T.
   cbv zeta in T.
   change (last (newL P r rs) 0=x) in E. rewrite E in T.
   exact (T Y J (ad_result _ _ (dkc d) (djc d) 0 W) M V (payment d r v) (bill P x g/15) EX EB U R). }
 split;[exact (proj1 (proj2 (Act 0)))|]. split;[exact (proj2 (proj2 (Act 0)))|].
 intro X. pose proof (proj1 (Act (Z.of_N X))) as T. rewrite N2Z.id in T. exact T.
Qed.
