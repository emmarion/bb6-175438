From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e261_pay lin3e263_age lin3e263_rule lin3e263_scheme lin3e263_tick lin3e273_birth lin3e273_lift lin3e273_local lin3e273_row lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e257_free lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e263_scheme lin3e263_rule lin3e273_local lin3e273_row lin3e273_lift lin3e273_birth lin3e263_tick.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Fixpoint permitted ds e mode Q r top {struct ds} : Prop :=
 match ds with
 | []=>False
 | d::tail=>
   let v:=valueAt d tail mode Q r top in
   payable d r v /\
   if fullAt Q then
     match tail with
     | []=>older mode=created /\ upperTime mode (Q+1)=1 /\ birthOK d e r v
     | _::_=>omitted mode<=Q/4 /\
         permitted tail e (older mode) (upperTime mode Q) (forecast d r v) top
     end
   else True
 end.
Local Opaque betweenD lin3e259_origin.recover forecast lin3e255_tick.tick localOK birthOK lin3e259_index.clockAt countAt upperTime fullAt.
Theorem timed_action d ds e mode Q r top s t :
 let more:=extra (d::ds) e mode Q in
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 timed (d::ds) (s::t) mode Q top ->
 permitted (d::ds) e mode Q r top ->
 exists out, acts d (ds++more) r s t out /\
 timed (d::ds++more) out mode (Q+1) (topAfter (d::ds) e mode Q r top).
Proof.
 revert d mode Q r s t. induction ds as [|f ds IH];intros d mode Q r s t more D K T F X B.
 - destruct X as (A & -> & <-).
   unfold more. cbn [permitted topAfter extra valueAt] in B |- *.
   destruct B as [L U]. destruct (fullAt Q) eqn:C.
   + destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
     destruct U as (M & P & G0). eexists. split.
     * exact (birth_action d e r rs G g gf L G0).
     * split;[exact (dated_reset d mode Q r rs G g gf A)|].
       rewrite M,P. split;[exact (conj (le_n 1) (conj eq_refl eq_refl))|].
       split;reflexivity.
   + destruct (free_step d mode Q s r (proj1 D) (proj1 T) F A C (paid_free _ _ _ _ _ A C L)) as (H & V & Y & _).
     eexists. split;[exact (tick_acts _ _ _ _ _ _ (slot_tick d [] s [] r H V))|].
     exact (conj Y (conj eq_refl (slot_next d s r (proj1 D) (proj1 T) F H))).
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (proj1 (linked_summary d f s u r (proj1 D) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   rewrite P,M in E.
   unfold more. cbn [permitted topAfter extra valueAt] in B |- *.
   rewrite E in B |- *. destruct B as [L U]. destruct (fullAt Q) eqn:C.
   + destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
     destruct U as [V R].
     pose proof (paid_forecast d f rs G g gf z u r (proj1 D) J (proj1 T) F Init L) as W.
     rewrite <-W in Init.
     destruct (IH f (older mode) (upperTime mode Q) _ z t (proj2 (proj2 D))
       (proj2 (proj2 (proj2 J))) (proj2 (proj2 T)) (initial_first _ _ _ _ _ J Init) Y R)
       as (out & Act & Next).
     eexists. split.
     * exact (lift_action d f _ r rs G g gf z t out L Act).
     * split;[exact (dated_reset d mode Q r rs G g gf A)|].
       rewrite (next_full mode Q (proj1 (Nat.eqb_eq _ _) C) V). exact Next.
   + destruct (free_step d mode Q s r (proj1 D) (proj1 T) F A C (paid_free _ _ _ _ _ A C L)) as (H & V & Z0 & Eq).
     rewrite app_nil_r. eexists. split;[exact (tick_acts _ _ _ _ _ _ (slot_tick d (f::ds) s (z::t) r H V))|].
     split;[exact Z0|]. rewrite Eq. exact Y.
Qed.
