From BusyCoq Require BB62 Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e323_land lin3e41_tow lin3e659_bound lin3e664_solid lin3e665_align lin3e675_turn lin3e675_zero lin3e716_iter lin3f27_fold lin3h05_origin lin3h07_young lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h17_e546_gate lin3h68_root lin3h70_root lin3h92_meter.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h15_base lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Section Site.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (markerAt 2 CR).
Local Notation QL := (lastTurnL ka).
Definition atRefusalC (FbN:N) (ws:list lin3f27_fold.rowD) (X:list run) (c:Q*tape) : Prop :=
 exists (T:list run) (post:list lev),
  lin3h07_young.freeAtT n FbN T QL post c /\ lin3e664_solid.intact d0 r0 QL (wideMarker d0 r0 (QL-1)) /\
  runsZ (dP d0) post T=rowsRuns ((d0,r0,CR,QL,rootRow)::ws) X.
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis First : lin3h68_root.rootFirstL true ka CR.
Hypothesis Ev2 : Nat.even CR=true.
Lemma over_date : lin3h68_root.firstOverL true ka CR.
Proof. exact (conj Lim Over). Qed.
Lemma root_longU : lin3e665_align.durable d0 r0 CR.
Proof.
 assert (K7:7<=ka) by (clear - K;lia).
 intros v i L J B.
 pose proof (lin3h70_root.bottom_ageL true ka CR K7 over_date) as Age.
 destruct (lin3e323_land.bottom_ledger ka 3 ltac:(clear - K;lia)) as (_ & _ & _ & Act & _).
 apply Act;[|exact B].
 rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
 pose proof (Nat.Div0.mul_div_le CR 2) as H.
 assert (I1:i<S v) by (clear - L J H;lia).
 assert (I2: @lin3h15_base.first_date true ka+S i<=S v) by (clear - L J Age H;lia).
 exact (proj2 (@lin3h15_e504_class.marker_class true ka (S v) i ltac:(clear - K;lia) I1) I2).
Qed.
Theorem root_keepU (t:nat) : lin3e716_iter.canKeep d0 r0 (CR+t) (savedCount d0 r0 CR mR t).
Proof.
 assert (K7:7<=ka) by (clear - K;lia).
 destruct (lin3h70_root.root_onceL true ka CR 0 K7 over_date First) as (Fit & Win). cbv zeta in Fit,Win.
 destruct (lin3h70_root.bottom_readyL true ka K7) as [V Rap].
 pose proof (lin3e675_turn.turn_forces _ _ _ Rap
   (lin3e675_zero.all_turns d0 r0 0 CR _ V eq_refl Rap Win CR ltac:(clear;lia))) as F.
 exact (lin3e716_iter.keep_later d0 r0 CR mR 0 V eq_refl Rap root_longU
   ltac:(unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (CR+1) 2) as HH;clear - HH;lia)
   Fit F (lin3h70_root.root_marksL true ka CR K7 over_date) t).
Qed.
Lemma date_early : lin3h05_origin.first_dateO true ka<=CR.
Proof.
 pose proof (lin3h70_root.bottom_ageL true ka CR K over_date) as A.
 unfold lin3h15_base.first_date in A. change (@lin3h15_base.irr true) with true in A. clear - A. lia.
Qed.
Lemma free_split (FbN:N) R j z (c:Q*tape) T w :
 lin3h07_young.freeAtT n FbN R j z c -> runsZ up z R=runsZ up w T -> lin3h07_young.freeAtT n FbN T j w c.
Proof. intros H E. unfold lin3h07_young.freeAtT,lin3e20_zone.denZ in *. cbv zeta in *. rewrite <-E. exact H. Qed.
Hypothesis Late : CR<QL.
Lemma last_countU : savedCount d0 r0 CR mR (QL-CR)=wideMarker d0 r0 (QL-1).
Proof.
 remember (QL-CR) as j eqn:E. destruct j as [|j];[exfalso;clear - E Late;lia|].
 cbn [lin3e716_iter.savedCount]. f_equal. clear - E. lia.
Qed.
End Site.
