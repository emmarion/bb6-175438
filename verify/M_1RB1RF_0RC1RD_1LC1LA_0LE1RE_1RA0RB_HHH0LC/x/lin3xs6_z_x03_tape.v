(* lin3xs6_z_x03_tape: lin3x03_tape WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x03_tape. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e331_unit lin3e41_tow lin3e594_prefix lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i39_rows lin3i42_link lin3xs6_z_i42_link lin3i44_pass lin3xs6_z_i44_pass lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e331_unit lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e725_tag.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i03_meter lin3i44_pass lin3xs6_z_i44_pass.
From L3 Require Import lin3x03_tape.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Definition enteredF (M:Z) m (fr:front) (q c:nat) (Rr:list run) (dst:Q*tape) : Prop :=
 metAt M m (stateG 9 (upperP (S m+2)) (fr,c)  q) (den Rr) dst.
Lemma entered_inst M m b q c Rr dst : enteredM M m b q c Rr dst -> enteredF M m (lin3i39_rows.entryFront b) q c Rr dst.
Proof. intro H. destruct b;exact H. Qed.
Theorem met_entered_frontF M m fr q c' d r u sc (B T:list run) (post:list lev) (src:Q*tape) :
 let P:=upperP (S m+2) in
 dP d=P -> 128<=P -> pricesFit d r u sc -> (c'=3 \/ (fr=F1 /\ c'=5)) -> 0<sc -> 64<=q -> q+slack fr+sc<=limit P ->
 runsZ P post T=trailRuns (lin3e594_prefix.passGaps d r u sc) B ->
 enteredF M m fr (q+slack fr) c' (runsZ P post T) src ->
 exists dst,src -[tm]->* dst /\ metAt M m (frontS 9 P (settle fr) (q+sc)) (den B) dst.
Proof.
 intros P Ed P0 [Len Tg] Cc Pos Q Lim W En. rewrite W in En. rewrite Ed in Tg.
 set (gs:=lin3e594_prefix.passGaps d r u sc) in *.
 refine (met_step M m _ _ _ (den B) src _ En).
 intros s H0.
 assert (Ok:gapsOKG (fr,c') (length gs)).
 { rewrite Len. destruct sc;[lia|]. destruct fr;try exact I. cbn. left. destruct Cc as [Cc|[Cc _]];[exact Cc|discriminate]. }
 destruct (gaps_G 9 P (fr,c') gs (q+slack fr) s ltac:(unfold rOK;lia) P0 Tg ltac:(lia) ltac:(rewrite Len;exact Lim) Ok H0)
   as (e & V & Me).
 rewrite Len in Me.
 do 2 eexists. exists e. split;[exact (trainM_ok _ _ _ V)|]. split.
 - unfold frontS. destruct sc as [|a];[lia|]. unfold stateG in Me.
   destruct Cc as [->|(-> & ->)];[destruct fr|];cbn [gapsG gapAdjG slack settle fst snd Nat.eqb] in *;
    match type of Me with lin3xs6_z_e714_reserve.margin _ _ _ _ ?x _ _ => replace x with (q+S a) in Me by lia end;exact Me.
 - rewrite trailRuns_den,markers. reflexivity.
Qed.
