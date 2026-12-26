From L3 Require lin3w08_lean lin3w08_rows lin3w09_orbit17 lin3w09_rows17.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex.
From L3 Require Import lin3w09_rows17 lin3w09_orbit17.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem rows17_closed : rows17.
Proof.
 
 Local Opaque Nat.add Nat.mul Nat.add Nat.mul L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e573_order.valueAt L3.lin3e570_row.rowPrice L3.lin3e570_row.rowIn L3.lin3i38_kept.cutFields L3.lin3e565_seed.thirdDate.
 split;[|split;[|split;[|split]]].
 - do 3 eexists. split;[exact lin3w08_rows.rect_two17d|split;apply le_n].
 - exact lin3w08_lean.lean_low.
 - exact lin3w08_rows.toll_two17.
 - intros j J. destruct (lin3w08_rows.rects17 j (Nat.le_trans _ _ _ J (proj1 (Nat.leb_le 4 10) eq_refl))) as (W & U & K & R & HU & HK).
   exists W,U,K. split;[exact R|]. clear R.
   do 5 (destruct j as [|j];[exact (conj HU HK)|]). exfalso. clear - J. lia.
 - intros j J. pose proof (lin3w08_rows.tolls17 j J) as T.
   do 5 (destruct j as [|j];[exact T|]). exfalso. clear - J. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.add Nat.mul L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e573_order.valueAt L3.lin3e570_row.rowPrice L3.lin3e570_row.rowIn L3.lin3i38_kept.cutFields L3.lin3e565_seed.thirdDate.
Theorem ties17_closed : ties17.
Proof.
 intros j [J1 J]. destruct (lin3w08_rows.rects17 j J) as (W & U & K & R & HU & HK).
 exists W,U,K. split;[exact R|]. clear R.
 do 5 (destruct j as [|j];[exfalso;clear - J1;lia|]).
 do 6 (destruct j as [|j];[clear - HU HK;unfold lin3w08_rows.Hf,lin3w08_rows.qf,Ht17,qt17 in *;cbn [Nat.pow] in *;lia|]).
 exfalso. clear - J. lia.
Qed.
