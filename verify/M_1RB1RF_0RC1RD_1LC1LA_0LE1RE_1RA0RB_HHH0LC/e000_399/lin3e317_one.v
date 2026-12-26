From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e273_local lin3e257_counts lin3e257_free lin3e258_forecast lin3e259_shape lin3e283_scheme lin3e263_age lin3e259_index lin3e263_tick lin3e258_scale lin3e259_linked lin3e259_origin lin3e263_rule lin3e283_age lin3e300_plan lin3e288_class lin3e290_funds lin3e313_peel lin3e288_lifts lin3e257_peak.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition carry_top d z Q r :=
 reset_top d r (recover d (clockAt Q) (countAt (source z) Q) r).
Local Opaque payable forecast recover betweenD.
Theorem send_one d f ds st hi t z Q r top :
 let rows:=d::f::ds in let u:=next_cash d z Q r in
 TowD rows -> fixedClass d -> TInv rows (st::hi::t) ->
 Firstd d r (rsOf st) -> scheduled rows (st::hi::t) z Q top ->
 regular d -> lin3e288_lifts.gates d ->
 fullAt Q=true -> due_here d z Q r ->
 Firstd f u (rsOf hi) /\ payable d r (brief st) /\
 forecast d r (brief st)=u /\ reset_top d r (brief st)=carry_top d z Q r.
Proof.
 intros rows u L K T R [B X] W G Full Due.
 pose proof (proj1 (proj2 L)) as Ch.
 destruct (link_exists _ _ _ _ _ _ Ch T) as [v Init].
 pose proof (linked_summary d f st v r (proj1 L) K (proj1 Init) R) as E.
 destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
 cbv zeta in E. rewrite C,M in E. unfold u,next_cash. rewrite (proj2 E).
 split;[exact (initial_first _ _ _ _ _ Ch Init)|].
 assert (Pay:payable d r (brief st)).
 { apply (proj2 (linked_payable d f st r v (proj1 L) (proj1 (proj2 (proj2 L))) Ch
   W G (proj1 T) R (proj1 Init))).
   unfold sizeTest. cbn [fst snd]. rewrite marker_brief,M. exact Due. }
 split;[exact Pay|]. split;[|unfold carry_top;rewrite (proj1 E);reflexivity].
 destruct (full_form _ _ _ B Full) as (rs & H & g & gf & ->).
 exact (paid_forecast d f rs H g gf hi v r (proj1 L) Ch (proj1 T) R Init Pay).
Qed.
