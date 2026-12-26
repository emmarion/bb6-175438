From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e230_enter lin3e257_gate lin3e257_budget lin3e273_local lin3e276_trail lin3e246_phase lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e276_enter lin3e276_stop lin3e258_forecast lin3e263_scheme lin3e263_age lin3e263_rule.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition last_test d r (v:fields) :=
 let '(j,_,a,b):=v in
 match a,b with
 | Some g, Some gf=>5<=dP d /\ short_input (dP d) (outR d r j) g gf
 | _,_=>False
 end.
Fixpoint stop_checks ds mode Q r top {struct ds} : Prop :=
 match ds with
 | []=>False
 | d::tail=>
    let v:=valueAt d tail mode Q r top in
    fullAt Q=true /\ payable d r v /\
    match tail with
    | []=>last_test d r v
    | _::_=>stop_checks tail (older mode) (upperTime mode Q) (forecast d r v) top
    end
 end.
Fixpoint stopped_rows ds ss r s n l Rt dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ stoppedOdd (S (Pnx P)) (den Rt 0inf) dst
                        (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf))
    | _::_=>stopped_rows tail t (forecast d r v) u m (ls l (btoks Bs)) Rt dst
    end
 | _,_=>False
 end.
Definition run_rows d ds row t r :=
 let P:=dP d in
 forall s n Y, (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=r)%Z ->
 forall l Rt, exists dst,
 upAt P l s n Y (denZ P (zoneT (d::ds) (row::t) []) Rt) -[tm]->+ dst /\
 stopped_rows (d::ds) (row::t) r s n l Rt dst.
Local Opaque payable forecast outR KR thirdGap measured_child stoppedOdd.
Lemma last_stop d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in
 LvD d -> InvLd d row -> Firstd d r rs -> payable d r (brief row) ->
 last_test d r (brief row) -> run_rows d [] row [] r.
Proof.
 intros row D H F B [J A]. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 destruct (short_carry d r rs G g gf J D H F B A s n Y S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (Run l Rt) as (dst & U & V).
 exists dst. split;[exact U|].
 exists Bs,u,m. exact (conj E (conj T (conj M (conj eq_refl V)))).
Qed.
