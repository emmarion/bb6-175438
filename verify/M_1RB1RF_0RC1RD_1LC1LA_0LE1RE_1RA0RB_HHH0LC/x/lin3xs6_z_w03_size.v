(* lin3xs6_z_w03_size: lin3w03_size WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w03_size. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e41_tow lin3e584_row lin3e671_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f59_rows lin3i17_zone lin3i42_link lin3xs6_z_i42_link lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3v05_step lin3v06_grow lin3v11_tie lin3xs6_z_v11_tie lin3v11_tielevel lin3xs6_z_v11_tielevel lin3v11_tierows lin3xs6_z_v11_tierows.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e671_law.
From L3 Require Import lin3e699_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e223_place.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3w03_size.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Fixpoint rowsAll2 (mg:Z) (P:nat) (f:gfront) (ws:list lin3f27_fold.rowD) (fs:list gfront) : Prop :=
 match ws,fs with
 | [],[] => True
 | (d,r,u,m,v)::ws',f'::fs' => dP d=P /\
    (forall lo hi,Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+4<=lin3e714_train.limit P ->
      lin3xs6_z_v11_tierows.rowGuardG2 mg d r u m v f lo hi) /\
    lin3v11_tierows.rowFrontG2 d r u m v f=f' /\ rowsAll2 (mg+1)%Z (Pnx P) f' ws' fs'
 | _,_ => False
 end.
Lemma all_okL2 ws : forall fs mg P f lo HI,
 rowsAll2 mg P f ws fs -> Z.to_nat (mg+Z.of_nat (length ws)-536870912)+(lin3f27_fold.liftP (length ws) P+39)<=lo ->
 HI+lin3f27_fold.rowsGrow ws+4<=lin3e714_train.limit P ->
 lin3xs6_z_v11_tielevel.okL2 mg P f lo HI ws fs.
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros fs mg P f lo HI A Lo Hi.
 - destruct fs;[exact I|destruct A].
 - destruct fs as [|f' fs];[destruct A|].
   cbn [rowsAll2] in A. destruct A as (EP & G & EF & Rest).
   cbn [lin3f27_fold.rowsGrow] in Hi. cbn [length lin3f27_fold.liftP] in Lo.
   cbn [lin3xs6_z_v11_tielevel.okL2]. split;[exact EP|]. split.
   + apply G;[pose proof (lin3i49_form.lift_le (length ws) (Pnx P));lia|lia].
   + split;[exact EF|]. apply IH;[exact Rest|clear -Lo;lia|].
     pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)). lia.
Qed.
Lemma cut_gen mg d r u m v (fr:lin3f27_link.front) (f':gfront) :
 u<m -> lin3i42_link.botOKG (dP d) (lin3f27_link.FE,3) v -> lin3i42_link.botG (lin3f27_link.FE,3) v=f' ->
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=lin3e714_train.limit (dP d) ->
   lin3xs6_z_i42_link.rowGuardG mg d r u m v (fr,3) lo hi) ->
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+4<=lin3e714_train.limit (dP d) ->
   lin3xs6_z_v11_tierows.rowGuardG2 mg d r u m v (fr,3) lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u m v (fr,3)=f'.
Proof.
 intros J Bg Fb G. split.
 - intros lo hi Lo Hi. exact (proj1 (lin3xs6_z_v11_tierows.guard_2 _ _ _ _ _ _ _ _ _ (G lo hi Lo ltac:(lia)))).
 - unfold lin3v11_tierows.rowFrontG2. replace (m-u) with (S (m-1-u)) by lia. cbn [lin3i42_link.midG].
   rewrite (lin3v11_tie.botG_2 _ _ _ Bg). exact Fb.
Qed.
Lemma tie_gen mg d r u m v0 (f g f':gfront) :
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> 128<=dP d -> lin3f59_rows.basicRow (d,r,u,m,v0) -> 0<u ->
 lin3i42_link.gapsOKG f (u/2) -> lin3i42_link.gapsG f (u/2)=g ->
 forall v,lin3i42_link.botOKG (dP d) g v -> lin3i42_link.botG g v=f' ->
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u u+4<=lin3e714_train.limit (dP d) ->
   lin3xs6_z_v11_tierows.rowGuardG2 mg d r u u v f lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u u v f=f'.
Proof.
 intros R0 R1 L B U Gk Eg v Bg Fb. split.
 - intros lo hi Lo Hi. apply lin3xs6_z_v11_tierows.guard_tie2;try assumption.
   + exact (lin3i17_zone.cut_gaps d r u m v0 B U).
   + rewrite Eg. exact (lin3v11_tie.botOK_2 _ _ _ Bg).
   + pose proof (tie_grow d r u). lia.
 - unfold lin3v11_tierows.rowFrontG2. rewrite Nat.sub_diag.
   change (lin3e716_iter.savedCount d r u (u/2) 0) with (u/2). cbn [lin3i42_link.midG].
   rewrite Eg. rewrite (lin3v11_tie.botG_2 _ _ _ Bg). exact Fb.
Qed.
