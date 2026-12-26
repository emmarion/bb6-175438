(* lin3xs6_z_i43_cut: lin3i43_cut WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i43_cut. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e227_upper lin3e257_budget lin3e27_geo lin3e318_three lin3e35_kap lin3e38_lvl lin3e38_sz lin3e39_inst lin3e41_tow lin3e514_deficit lin3e555_order lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_prefix lin3e695_drop lin3e695_turn lin3e698_toll lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e725_tag lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f57_rear lin3xs6_z_f57_rear lin3h32_line lin3h42_rect lin3h95_rows lin3h97_scan lin3i37_row lin3i42_link lin3xs6_z_i42_link lin3i43_lean lin3i43_root.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3e221_loop lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h42_rect.
From L3 Require Import lin3i43_cut.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Local Notation rowRect := lin3h42_rect.rowRect.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation plainRow := lin3e725_tag.plainRow.
Local Notation guardsW := lin3h97_scan.guardsW.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation viable := lin3e664_prefix.viable.
Local Notation rapid := lin3e318_three.rapid.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation FE := lin3f27_link.FE.
Local Opaque lin3e573_order.valueAt.
Section Cut.
Variables (d:ldat) (r:Z) (i u m jT:nat).
Hypothesis V : viable d r.
Hypothesis P4 : dP d mod 4=0.
Hypothesis Rs : (forall y,(dlam d*y+dkap d) mod 4=3)%Z.
Hypothesis Li : dlam d=lamT i.
Hypothesis Ra : rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r u.
Hypothesis Tl : (tollL (dP d)<=lin3e570_row.rowPrice d r u)%Z.
Hypothesis Pf : pricesFit d r u (u/2).
Hypothesis U2 : 2<=u.
Hypothesis UM : u<m.
Hypothesis Pos : (valueAt d r (m-1) 0<=APz (dP d))%Z.
Hypothesis Two : jT+2<=u/2 /\ (tollL (dP d)<=valueAt d r u jT)%Z.
Lemma plain_cut : plainRow d r.
Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma pos_cut v : u<=v -> v<m -> 0<wideMarker d r v.
Proof.
 intros A B. apply lin3i43_root.pos_wide;[lia|].
 destruct Ra as (L & _).
 exact (Z.le_trans _ _ _ (under_mono d r v (m-1) V ltac:(lia) ltac:(lia)) Pos).
Qed.
Lemma keep_cut t : lin3e716_iter.canKeep d r (u+t) (savedCount d r u (u/2) t).
Proof.
 destruct (lin3i37_row.turn_atoms d r u i V Ra Li Lu Mk Tl) as (F & Fo & Du & _).
 exact (lin3e716_iter.keep_later d r u (u/2) i V Li Ra Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) F Fo Mk t).
Qed.
Lemma first_cut : wideMarker d r u+2<=u/2.
Proof.
 destruct Ra as (_ & _ & _ & _ & AT & _). destruct Two as [J T].
 pose proof (proj2 (lin3e663_drift.reached_bar d r u jT ltac:(lia) ltac:(lia))) as Wd. lia.
Qed.
Lemma short_cut : lin3f57_rear.shortKeep d r u (m-u).
Proof.
 destruct (lin3i37_row.turn_atoms d r u i V Ra Li Lu Mk Tl) as (F & Fo & Du & _).
 split;[exists i;exact Li|]. split;[exact Du|]. split;[exact F|]. split;[exact Fo|]. split;[exact Mk|].
 intros a A. split;[apply pos_cut;lia|].
 destruct a as [|a];cbn [lin3e716_iter.savedCount].
 - rewrite Nat.add_0_r. exact first_cut.
 - pose proof V as (D & _ & C & _).
   pose proof (keep_cut a) as (_ & _ & Fa & _).
   destruct (lin3e663_drift.next_bar d r (u+a) i D C Li Fa) as [_ B].
   pose proof (retreat_two i) as R2.
   pose proof (pos_cut (u+S a) ltac:(lia) ltac:(lia)) as P.
   replace (u+S a) with (S (u+a)) in * by lia. lia.
Qed.
Theorem cut_layers : guardsW d r u (u/2) (m-u).
Proof.
 apply lin3h97_scan.guards_weak. exact (lin3h95_rows.guards_cut d r u (m-u) plain_cut Ra Pf short_cut).
Qed.
Theorem cut_saved : savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof.
 replace (m-u) with (S (m-1-u)) by lia. rewrite lin3i43_root.saved_last. f_equal. lia.
Qed.
Theorem cut_positive : 0<savedCount d r u (u/2) (m-u).
Proof. rewrite cut_saved. apply pos_cut;lia. Qed.
Theorem cut_last : pricesFit d r m (savedCount d r u (u/2) (m-u)).
Proof.
 rewrite cut_saved. pose proof (lin3e725_tag.emitted_tags d r (m-1) plain_cut) as H.
 replace (S (m-1)) with m in H by lia. exact H.
Qed.
Theorem cut_guard (k:nat) mg (v:lin3e257_budget.fields) (fr:lin3f27_link.front) lo hi :
 7<=k -> i<=k -> dP d=PL k (S i) -> dkap d=kapT k i -> 2*(8*k+64+8*i)<=u ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) ->
 lin3i42_link.botOKG (dP d) (FE,3) v ->
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=lin3e714_train.limit (dP d) ->
 lin3xs6_z_i42_link.rowGuardG mg d r u m v (fr,3) lo hi.
Proof.
 intros K I EP EK Ub R0 R1 Bg Lo Hi. unfold lin3xs6_z_i42_link.rowGuardG. cbv zeta.
 destruct (lin3i43_lean.lean_any d r k i u K I EP Li EK plain_cut Ra Ub) as (_ & HA & HB & HC).
 assert (P128:128<=dP d).
 { rewrite EP. pose proof (lin3i43_lean.pl_grow k i) as G.
   pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as B. revert G. cbn [lin3e38_lvl.PL]. unfold Pnx,PK. lia. }
 pose proof cut_positive as CP.
 split;[exact R0|]. split;[exact R1|]. split;[exact P128|].
 split;[intros _;exact (conj P128 (conj Lu (conj HA (conj HB HC))))|]. split;[exact cut_layers|].
 split;[exact cut_last|].
 destruct (savedCount d r u (u/2) (m-u)) as [|c] eqn:Ec;[exfalso;lia|].
 split;[unfold lin3i42_link.gapsOKG;cbn [fst snd];destruct fr;auto|].
 split;[intros _;destruct fr;cbn;split;try reflexivity;discriminate|].
 split;[|exact (conj Lo Hi)].
 replace (m-u) with (S (m-1-u)) by lia. exact Bg.
Qed.
End Cut.
