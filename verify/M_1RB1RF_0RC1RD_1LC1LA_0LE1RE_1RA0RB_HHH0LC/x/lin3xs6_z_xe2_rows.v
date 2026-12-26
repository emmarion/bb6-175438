(* lin3xs6_z_xe2_rows: lin3xe2_rows WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xe2_rows. *)
From L3 Require lin3e227_upper lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e756_wide lin3e765_back lin3e766_base lin3e766_roll lin3e766_view lin3e767_back lin3e767_four lin3e767_law lin3e767_paid lin3e767_rows lin3e766_rows lin3e768_choose lin3e769_test lin3e772_test lin3e774_residue lin3e775_choice lin3e776_step lin3e777_child lin3e777_choice lin3e777_step lin3e785_join lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f34_rows lin3f49_data lin3f49_tail lin3i14_e785_join lin3i14_f49_tail lin3i42_link lin3xs6_z_i42_link lin3i48_shape lin3i49_final lin3i49_rows lin3w01_ties lin3w03_size lin3xs6_z_w03_size lin3w12_guards lin3xs6_z_w12_guards lin3w36_row lin3xs6_z_w36_row lin3w54_third lin3w54_spent lin3xs6_z_w54_spent lin3w54_wlevel lin3xs6_z_w54_wlevel lin3e566_law lin3e41_fin lin3e565_tail lin3i04_ten lin3f29_tail lin3i14_f29_tail lin3e572_depth lin3e572_real lin3xe2_row lin3xs6_z_xe2_row lin3e223_place.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
Import ListNotations.
From L3 Require Import lin3xe2_rows.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowsAll2 := lin3xs6_z_w03_size.rowsAll2.
Local Notation freeAt := lin3xs6_z_w12_guards.freeAt.
Local Notation gfront := lin3i42_link.gfront.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation d3 k := (d4K k 0 0 0).
Local Notation r3 k := (thirdValue k 0).
Local Notation m3 k := (thirdLength (horizonX k)).
Lemma all_cons mg d r u m v f f' ws fs : freeAt mg (d,r,u,m,v) f f' -> rowsAll2 (mg+1) (Pnx (dP d)) f' ws fs -> rowsAll2 mg (dP d) f ((d,r,u,m,v)::ws) (f'::fs).
Proof. intros (A & B) C. cbn [lin3xs6_z_w03_size.rowsAll2]. exact (conj eq_refl (conj A (conj B C))). Qed.
Lemma rowX_cons mg d r u m f f' ws fs : freeAt mg (rowX d r u m) f f' -> rowsAll2 (mg+1) (Pnx (dP d)) f' ws fs -> rowsAll2 mg (dP d) f (rowX d r u m::ws) (f'::fs).
Proof. unfold rowX. destruct (isLow d r u m);intros A B;exact (all_cons _ _ _ _ _ _ _ _ _ _ A B). Qed.
Theorem tail_all k z f f2 f3 fs w2 : 7<=k -> (let '(d,_,_,_,_):=w2 in dP d=Pnx (upperP k)) ->
 freeAt 10 w2 f f2 -> freeAt 11 (row3 k) f2 f3 -> rowsAll2 12 (dP (profile k 0)) f3 (upRows k (S z)) fs ->
 rowsAll2 10 (Pnx (upperP k)) f (w2::tailX k z) (f2::f3::fs).
Proof.
 intros K. destruct w2 as [[[[d r] u] m] v]. intros Ed A B C. unfold tailX. rewrite <-Ed at 1.
 assert (E3:Pnx (dP (d3 k))=dP (profile k 0)) by (rewrite (lin3i49_rows.dp4 k (k-7) ltac:(lia));reflexivity).
 refine (all_cons 10 d r u m v f f2 _ _ A _). change (10+1)%Z with 11%Z.
 rewrite Ed. change (Pnx (Pnx (upperP k))) with (dP (d3 k)).
 unfold row3 in *. destruct (lin3e768_choose.extra k).
 - unfold lin3f34_rows.paidRow in *. cbv zeta in *. refine (all_cons 11 _ _ _ _ _ f2 f3 _ _ B _). change (11+1)%Z with 12%Z.
   change (dP (lin3e572_depth.desc (lin3e572_real.thirdData k 0))) with (dP (d3 k)). rewrite E3. exact C.
 - refine (rowX_cons 11 _ _ _ _ f2 f3 _ _ B _). change (11+1)%Z with 12%Z. rewrite E3. exact C.
Qed.
