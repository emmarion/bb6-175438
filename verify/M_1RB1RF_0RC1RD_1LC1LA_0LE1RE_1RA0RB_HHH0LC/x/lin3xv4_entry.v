From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e584_row lin3e584_plan lin3e636_base lin3e653_find lin3e729_caller lin3e729_inner lin3e756_wide lin3e763_chain lin3e764_frame lin3e764_clock lin3e765_back
 lin3e767_four lin3e767_rows lin3e768_choose lin3e769_rows lin3e769_entry lin3e769_width lin3e690_price lin3e786_fields lin3e786_test lin3e786_switch lin3f27_fold lin3f49_tail lin3f29_tail
 lin3i14_f49_tail lin3i14_f29_tail lin3i14_e769_rows lin3i14_e769_entry lin3i14_e756_wide lin3i22_rear lin3v05_end lin3xs4_product lin3xs4_parts lin3xs4_stop
 lin3xu0_state lin3xu0_arr lin3xu8_carry lin3xu8_pass lin3xu8_pre lin3xu8_three lin3e766_view lin3e650_root lin3e762_edge lin3e570_row lin3e674_clock lin3e642_pay lin3e764_upper lin3e653_start lin3e666_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
From L3 Require lin3b2_rle lin3xu8_entry lin3xs4_roots lin3xt2_prod lin3xv4_state lin3xv4_three lin3xv4_pass lin3xv4_prod lin3xv4_two.
(* lin3xv4_entry (stage lin3xv4): THE ENTRY OVER ANY MIXED LIST OF ROWS, leaning ones included at any row.  Level a variable (k = z+7).
   PassL B : from the entry's caller state to row two's turn, the rows from three up leave the runs B R (a map; a leaned row is not a rowD).
   pass_mixed : row three any state but Carry (Lean allowed), rows four and up quiet, spent or Lean.
   entry_two : row two Lean over any B that passes;  entry_plain : row two ordinary (SecondLaw) over any B that passes. *)
Local Notation profile := lin3e584_row.profile.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation topOK := lin3xs4_product.topOK.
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
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Definition PassL (B:list run->list run) : Prop := forall R c,
 lin3e650_root.callerState n (windowRows k z) (profile k (S z)) (lin3e584_plan.amount k (S z)) R (lin3e765_back.indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (B R) dst.
Theorem pass_old tl : lin3xu8_entry.Pass n0 z tl -> PassL (rowsRuns tl).
Proof. intro H. exact H. Qed.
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
   split;[exact (lin3xs4_parts.top_warm n0 z Kz Z1 Zb _ _ _ _ _ Full St Bv)|]. rewrite <-Ew. exact At.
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
   split;[exact (lin3xs4_parts.top_ice n0 z Kz Z1 Zb _ _ _ _ Full St Af)|]. rewrite <-Ew. exact At.
Qed.
Theorem pass_mixed us U3 s3 : length us=S z -> lin3xv4_pass.noCarryE us=true -> s3<>Reg Carry -> lin3xv4_state.eFacts k 1 ((U3,s3)::us) ->
 PassL (lin3xv4_state.erowsB k 1 false ((U3,s3)::us)).
Proof.
 intros Ln N N3 F R c Start. cbn [lin3xv4_state.eFacts] in F. destruct F as (F3 & _ & _ & Fs). assert (K:7<=k) by lia.
 destruct (lin3xv4_pass.descentE n z us Kz Ln N Fs z _ c (le_n z) Start) as (d1 & Run1 & At1).
 rewrite firstn_all2 in At1 by lia.
 assert (Eb:lin3xv4_state.erowsB k 1 false ((U3,s3)::us) R=lin3xv4_state.erowB k 1 false s3 (lin3xv4_state.erowsB k 2 false us R)).
 { cbn [lin3xv4_state.erowsB]. destruct s3 as [s|];[destruct s;try reflexivity;exfalso;exact (N3 eq_refl)|reflexivity]. }
 rewrite Eb. destruct s3 as [s|].
 - destruct (lin3xu8_three.third_any n _ d1 s K ltac:(intro E;apply N3;rewrite E;reflexivity) F3 At1) as (d2 & Run2 & At2).
   exists d2. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. exact At2.
 - destruct (lin3xv4_three.third_lean n _ d1 K F3 At1) as (d2 & Run2 & At2).
   exists d2. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. exact At2.
Qed.
Theorem entry_two R B : lin3xv4_state.LeanF k 0 -> PassL B -> lin3xs4_roots.RootLawB n0 R ->
 lin3xv4_prod.EntryL n0 z (lin3xt2_prod.ofOld n0 R) (fun X=>lin3xv4_state.erowB k 0 false Lean (B X)).
Proof.
 intros Lf Ps Rl src Start Nx. destruct (two_map B src Ps Nx) as (mid & X & R1 & Top & Bt).
 destruct (lin3xv4_two.lean_two n0 _ mid ltac:(lia) Lf Bt) as (root & R2 & At). destruct (Rl _ root At) as (c & R3 & Site).
 exists c,X. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 R2) R3)|]. split;[exact Top|exact Site].
Qed.
Theorem entry_plain R Cr w2 B : PassL B -> lin3xs4_parts.RootLaw n0 Cr R -> lin3xs4_parts.SecondLaw n0 Cr w2 ->
 lin3xv4_prod.EntryL n0 z (lin3xt2_prod.ofOld n0 R) (fun X=>rowsRuns [w2] (B X)).
Proof.
 intros Ps Rl (S2 & Sl) src Start Nx. destruct (two_map B src Ps Nx) as (mid & X & R1 & Top & Bt).
 assert (K:7<=k) by lia.
 destruct (lin3e786_fields.to_root n _ mid K (proj1 (lin3e786_test.second_decides k K) S2) Bt) as (root & R2 & At).
 destruct (Rl _ root At) as (c & R3 & Site). rewrite Sl in Site.
 exists c,X. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 R2) R3)|]. split;[exact Top|exact Site].
Qed.
End Entry.
