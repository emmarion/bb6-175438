(* lin3ya8_z_xv4_entry: lin3xv4_entry over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya6/gen8c.py (generator of lin3ya8): only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3e584_row lin3e584_plan lin3e729_inner lin3e756_wide lin3e763_chain lin3e765_back lin3e769_width lin3e690_price lin3f27_fold lin3f49_tail lin3i14_f49_tail lin3i14_e756_wide lin3i22_rear lin3v05_end lin3ya3_z_xs4_product lin3ya3_z_xs4_parts lin3xu0_state lin3xu8_pre lin3e650_root.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e20_zone lin3e41_tow.
Import ListNotations.
From L3 Require lin3b2_rle lin3xu8_entry lin3xv4_state.
From L3 Require Import lin3xv4_entry.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Notation profile := lin3e584_row.profile.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation topOK := lin3ya3_z_xs4_product.topOK.
Local Notation windowRows := lin3e763_chain.windowRows.
Local Notation run := lin3b2_rle.run.
Local Notation Lean := lin3xv4_state.Lean.
Local Notation Reg := lin3xv4_state.Reg.
Local Notation Carry := lin3xu0_state.Carry.
Section Entry.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Definition PassL (B:list run->list run) : Prop := forall R c,
 lin3e650_root.callerState n (windowRows k z) (profile k (S z)) (lin3e584_plan.amount k (S z)) R (lin3e765_back.indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (B R) dst.
Theorem two_map B (src:Q*tape) : PassL B -> nextAt n0 z false (Wk n z) src ->
 exists mid X,src -[tm]->+ mid /\ topOK n0 z X /\ lin3e729_inner.beforeTwo n (B X) mid.
Proof.
 intros Ps Nx. assert (K:7<=k) by lia.
 destruct Nx as [(b & v & T0 & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner) by (unfold lin3e769_width.outputRoute;destruct z as [|z'];[lia|reflexivity]).
   rewrite Zo in W.
   destruct (lin3f49_tail.history_v n b v _ _ z Inner src W ltac:(discriminate)) as (_ & c & P0 & Ten).
   replace (level n-7-z) with 0 in Ten by lia.
   destruct Ten as (s & p & rho & v' & R & w & Lo & Pay & Rear & C & H & Data).
   destruct Data as ((w0 & E0 & _ & Full) & St). replace (level n-7-z) with 0 in E0,Full by lia.
   pose proof (lin3xu8_pre.same_tail8 k z w w0 R E0) as Ew.
   rewrite Nat.add_0_r in C.
   destruct (Ps _ c (lin3xu8_entry.ten_state n0 z Kz Z1 w R c C)) as (d2 & Run & At).
   exists d2,(runsZ T w0 R). split;[exact (progress_evstep_trans _ _ _ _ P0 Run)|].
   split;[exact (lin3ya3_z_xs4_parts.top_warm n0 z Kz Z1 Zb _ _ _ _ _ Full St Bv)|]. rewrite <-Ew. exact At.
 - assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (lin3i14_f49_tail.history_v n true u _ _ z Inner src W ltac:(discriminate)) as (_ & c & P0 & Ten).
   replace (level n-7-z) with 0 in Ten by lia.
   destruct Ten as (s & p & rho & v' & R & w & Lo & Pay & Rear & C & H & Data).
   destruct Data as ((w0 & E0 & _ & Full) & St). replace (level n-7-z) with 0 in E0,Full by lia.
   pose proof (lin3xu8_pre.same_tail8 k z w w0 R E0) as Ew.
   rewrite Nat.add_0_r in C.
   destruct (Ps _ c (lin3xu8_entry.ten_state n0 z Kz Z1 w R c C)) as (d2 & Run & At).
   exists d2,(runsZ T w0 R). split;[exact (progress_evstep_trans _ _ _ _ P0 Run)|].
   split;[exact (lin3ya3_z_xs4_parts.top_ice n0 z Kz Z1 Zb _ _ _ _ Full St Af)|]. rewrite <-Ew. exact At.
Qed.
End Entry.
