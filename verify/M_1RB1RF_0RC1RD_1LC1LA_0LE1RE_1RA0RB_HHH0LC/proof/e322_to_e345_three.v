(* 29 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d31_to_e16_pi e105_to_e107_skel e111_to_e612_bound e115_to_e362_gate e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e210_to_e221_start e213_to_e220_choice e213_to_e221_partial e227_to_e335_child e227_to_e610_mature
 e229_to_e549_four e231_to_x06_open e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget
 e267_to_e581_range e272_to_e317_one e274_to_e318_result e27_to_e28_merge e27_to_e38_up e305_to_e312_root e308_clock_to_five e309_factors_to_numbers
 e30_to_e40_chk e313_to_e593_input e315_to_e316_place e315_to_e406_one e331_pack_to_pack e33_to_e115_p10 e36_to_e78_old e39_to_e365_tight
 e39_to_e523_paid e39_to_w08_pow e48_to_e88_norm e51_to_e111_item e51_to_e93_frz e74_to_e196_spill e77_to_perf_ta e83_to_e89_tokj e87_to_e608_exact
 e89_to_e701_range m1_to_m2_reent.
From L3 Require lin3e336_object.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e336_front.
Import lin3e111_item lin3e51_sweepv lin3b2_rle lin3e333_frozen lin3e123_chk lin3e123_tg lin3e123_data String.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope list_scope.
Definition rest_classes xs R :=
 exists its gs g, den R 0inf = itemsV (its++[XO (OA gs g)]) 0inf /\
 Forall2 inItB its (map toIt xs) /\ segsOK gs (map toSeg r5_ss).
Definition old6 := skipn 6 older_classes.
Local Opaque older_classes lin3e223_place.upperP lin3e206_single.single.
End lin3e336_front.

Module lin3e336_piece.
Import lin3e323_place lin3e41_tow lin3e111_item lin3e331_unit lin3e0_fastphi lin3e336_object lin3e336_rows lin3b2_rle lin3e20_zone lin3e223_place
 lin3e323_base lin3e123_chk lin3e123_tg.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition placed_run P g R := trailRuns [(6*LpF P)%N] (runsA P (Some g) R).
Definition StepRow P k R T :=
 exists it, den R 0inf=itemsV [it] (den T 0inf) /\ inItB it (toIt (row_class P k)).
Lemma piece P gs g R : 1<=P -> marks_ok P gs -> end_ok P g ->
 StepRow P (length gs) (trailRuns gs (placed_run P g R)) R.
Proof.
 intros B M E. exists (pack_row P gs g). split.
 - unfold placed_run. rewrite <-split_trail,trailRuns_den. exact (packed_unit _ _ _ _ B).
 - exact (match_row P gs g B M E).
Qed.
Lemma detach d r xs R :
 runsZ (dP d) (paid_zone d r xs) R=
 trailRuns (row_gaps d r xs) (placed_run (dP d) (row_pay d r xs) R).
Proof. unfold paid_zone. cbn [runsZ]. rewrite split_trail. reflexivity. Qed.
Lemma row_positive : 1<=upperP 5.
Proof. unfold upperP,Pnx. lia. Qed.
Local Opaque upperP lin3e259_block.currentR lin3e316_cross.valid_writes Firstd.
End lin3e336_piece.

Module lin3e337_keep.
Import lin3b2_rle lin3e41_tow lin3e38_up lin3e34_tr lin3e11_inv lin3e20_zone lin3e316_cross lin3e259_shape lin3e227_relay lin3e221_loop lin3e259_block
 lin3e283_live lin3e257_measured lin3e323_land lin3e263_age lin3e283_age lin3e283_scheme lin3e323_base.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition leftover d j xs Rt := trailRuns (gapsOf (dP d) (skipn j xs)) Rt.
Definition rest_row P (st:lst) Rt :=
 let '(_,G,x,y):=st in trailRuns [G] (runsA P x (runsB P y Rt)).
Lemma rest_row_ok P st Rt :
 denZ P [lvOf P st] Rt=den (trailRuns (gapsOf P (rsOf st)) (rest_row P st Rt)) 0inf.
Proof.
 destruct st as [[[xs G] x] y]. unfold denZ. cbn [lvOf runsZ rsOf fst].
 rewrite split_trail. reflexivity.
Qed.
Definition Keep n N l v A Q (b:nat->nat) (T:nat->list run->Prop) c :=
 let ka:=level n in let d:=lowD ka v in let r:=currentR ka A Q in
 exists xs Rt, length xs=b Q /\ valid_writes d xs /\ Firstd d r xs /\
 T Q (leftover d (b (Q+1)) xs Rt) /\
 Relay n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l
    (den (trailRuns (gapsOf (dP d) xs) Rt) 0inf) c.
Theorem keep_root n N l Rt v A z Q top c (b:nat->nat) (T0:nat->list run->Prop) :
 let ka:=level n in let d:=lowD ka v in
 b Q=countAt (source z) Q ->
 T0 Q (leftover d (b (Q+1)) (rsOf (hd ([],0%N,None,None) (rows_at [d] z Q (currentR ka A Q) top)))
   (rest_row (dP d) (hd ([],0%N,None,None) (rows_at [d] z Q (currentR ka A Q) top)) Rt)) ->
 DatedInv n N l Rt [d] A z Q top c ->
 Keep n N l v A Q b T0 c.
Proof.
 intros ka d Z0 Tail [X [T [F R]]].
 change (currentR ka A Q) with (currentR (level n) A Q) in Tail. destruct (rows_at [d] z Q (currentR (level n) A Q) top) as [|st t];[contradiction|].
 pose proof (proj2 (proj2 (proj1 X))) as M. rewrite marker_brief in M.
 pose proof (rest_row_ok (dP d) st Rt) as E.
 change (Relay n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l (denZ (dP d) [lvOf (dP d) st] Rt) c) in R.
 rewrite E in R.
 exists (rsOf st),(rest_row (dP d) st Rt). rewrite Z0. refine (conj M (conj _ (conj (proj2 F) (conj Tail R)))).
 destruct (proj1 (proj1 T)) as (U & B & G & P).
 destruct (bottom_ledger ka v ltac:(unfold ka,level;lia)) as (_ & _ & L & _).
 refine (conj U (conj _ (conj G P))).
 eapply Forall_impl;[|exact B]. intros x H. cbv beta in H. exact (conj (proj1 H) (Z.le_trans _ _ _ (proj2 H) L)).
Qed.
End lin3e337_keep.

Module lin3e322_return.
Import lin3e319_cut lin3e257_measured lin3e317_one lin3e259_block String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Definition post196 := carry_top (lowD 5 3) stamp5 195 (currentR 5 8 195).
Local Opaque lin3e283_live.DatedInv currentR lin3e137_cnt.cntA lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e318_path.at_choice lin3e316_turn.changed lin3e316_place.place_guard.
End lin3e322_return.

Module lin3e323_stride.
Import lin3r_rules lin3e221_loop lin3e323_base lin3e323_relay lin3e255_depth lin3e318_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ready_at n N v A (b:nat->nat) q :=
 0<b (q+1)<=b q /\ budget n N A q /\ front_cost (level n) v A q (b (q+1)).
Local Opaque ready_at.
End lin3e323_stride.

Module lin3e324_schedule.
Import lin3e259_block lin3e323_relay lin3e323_stride lin3e36_resK lin3e36_res lin3e221_start lin3e221_loop lin3e268_sizes lin3e308_five lin3e324_cost
 lin3e35_kap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition prefix5 q := Nat.min 104 (119-18*(q-196)).
Lemma schedule q : 196<=q<=201 ->
 0<prefix5 (q+1)<=prefix5 q /\ front_cost 5 3 8 q (prefix5 (q+1)).
Proof.
 intro H. split;[unfold prefix5;lia|].
 replace (prefix5 (q+1)) with (lineR (q-196)) by (unfold lineR,prefix5;lia).
 pose proof (six_prices (q-196) ltac:(lia)) as T.
 replace (196+(q-196)) with q in T by lia. exact T.
Qed.
Lemma space5 q : q<=201 ->
 2*pairsAt 8 (q+1)<=count5 /\ fitsK 5 (basePair 5 (pairsAt 8 q)+10).
Proof.
 intro H. pose proof chunks_five as C.
 assert (P:Z.of_nat (PbK 5)=7848%Z) by (vm_compute;reflexivity).
 assert (I:i0K 5=4) by reflexivity.
 unfold pairsAt,fitsK,basePair. split;[clear -C H;lia|split;clear -P I H;lia].
Qed.
Lemma range5 q : 196<=q<196+5 -> ready_at 1 count5 3 8 prefix5 q.
Proof.
 intro H. destruct (schedule q ltac:(lia)) as [P B].
 destruct (space5 q ltac:(lia)) as [U F].
 exact (conj P (conj (conj U (conj F (proj2 (five_gates (q+2)) ltac:(clear -H;lia)))) B)).
Qed.
End lin3e324_schedule.

Module lin3e338_six.
Import String lin3e319_cut lin3e257_measured lin3e259_block lin3e38_up lin3e283_scheme lin3e322_return lin3e324_schedule lin3e41_tow lin3e337_keep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e283_live.DatedInv currentR lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice
 lin3e316_turn.changed lin3e316_place.place_guard lin3e137_cnt.cntA lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres prefix5
 lin3e96_ind.nnL lin3e94_trunc.TrS.
Definition entry_row :=
 hd ([],0%N,None,None) (rows_at [lowD 5 3] stamp5 196 (currentR 5 8 196) post196).
Definition below_six Rt :=
 leftover (lowD 5 3) (prefix5 (196+1)) (rsOf entry_row)
  (rest_row (dP (lowD 5 3)) entry_row Rt).
Local Opaque Keep leftover rest_row.
End lin3e338_six.

Module lin3e339_entry.
Import lin3e41_tow lin3e38_up lin3e11_inv lin3e316_cross lin3e259_shape lin3e223_place lin3e221_loop lin3e259_block lin3e283_live lin3e257_measured
 lin3e323_land lin3e263_age lin3e283_age lin3e283_scheme lin3e338_six.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma older_row n N l Rt v A z Q top c :
 let ka:=level n in let d:=lowD ka v in
 let xs:=rsOf (hd ([],0%N,None,None) (rows_at [d] z Q (currentR ka A Q) top)) in
 DatedInv n N l Rt [d] A z Q top c ->
 length xs=countAt (source z) Q /\ valid_writes d xs /\ Firstd d (currentR ka A Q) xs.
Proof.
 intros ka d xs [X [T [F R]]]. unfold xs,ka. clear R.
 destruct (rows_at [d] z Q (currentR (level n) A Q) top) as [|st t];[contradiction|].
 pose proof (proj2 (proj2 (proj1 X))) as M. rewrite marker_brief in M.
 refine (conj M (conj _ (proj2 F))).
 destruct (proj1 (proj1 T)) as (U & B & G & P).
 destruct (bottom_ledger ka v ltac:(unfold ka,level;lia)) as (_ & _ & L & _).
 refine (conj U (conj _ (conj G P))).
 eapply Forall_impl;[|exact B]. intros x H. cbv beta in H. exact (conj (proj1 H) (Z.le_trans _ _ _ (proj2 H) L)).
Qed.
Definition first_three := gapsOf (upperP 5) (skipn 101 (rsOf entry_row)).
Local Opaque currentR valid_writes Firstd entry_row.
End lin3e339_entry.

Module lin3e340_item.
Import lin3e259_block lin3e257_measured lin3e41_tow lin3e11_inv lin3e20_zone lin3e323_base lin3e336_piece lin3e319_cut lin3e339_entry lin3e339_middle
 lin3e336_front lin3e340_dated lin3e337_keep lin3e338_six lin3e316_turn lin3e316_place lin3e316_blocks lin3e34_tr lin3e38_up.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition old7 := skipn 1 old6.
Import lin3e283_scheme lin3e317_one.
Lemma clear_row d z Q r r' Rt :
 let st:=hd ([],0%N,None,None)
    (rows_at [d] z (S Q) r' (carry_top d z Q r)) in
 rest_row (dP d) st Rt=trailRuns [carry_gap d z Q r] Rt.
Proof. reflexivity. Qed.
Lemma cleared_split d z Q r r' Rt i :
 let st:=hd ([],0%N,None,None)
    (rows_at [d] z (S Q) r' (carry_top d z Q r)) in
 leftover d i (rsOf st) (rest_row (dP d) st Rt) =
 trailRuns (gapsOf (dP d) (skipn i (rsOf st))) (trailRuns [carry_gap d z Q r] Rt).
Proof. intro st. exact (f_equal (trailRuns (gapsOf (dP d) (skipn i (rsOf st)))) (clear_row d z Q r r' Rt)). Qed.
Lemma top_split Rt : below_six Rt=trailRuns first_three (trailRuns [paid195] Rt).
Proof.
 exact (cleared_split (lowD 5 3) stamp5 195 (currentR 5 8 195) (currentR 5 8 196) Rt 101).
Qed.
Lemma mid_split d r st es ts j Rt :
 changed d r st j es ts Rt=trailRuns (next_marks d r j)
   (placed_run (dP d) (next_pay d r j) (behind d es st ts j Rt)).
Proof.
 unfold changed. cbn [front_row lvOf runsZ runsB]. rewrite split_trail. reflexivity.
Qed.
Lemma mid_len d r j : length (next_marks d r j)=j.
Proof. unfold next_marks,gapsOf. rewrite !length_map,length_seq. reflexivity. Qed.
Lemma one_mark g gs R : trailRuns (g::gs) R=trailRuns [g] (trailRuns gs R).
Proof. reflexivity. Qed.
Local Opaque next_marks next_pay first_three paid195 lin3e340_class.mark lin3e336_rows.marks_ok lin3e336_rows.end_ok behind.
End lin3e340_item.

Module lin3e325_branch.
Import lin3e221_full lin3e221_blocks.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition split_test ka h f :=
 enables ka h f /\ mergeOK ka (h+2) (S f) /\ ~enables ka (h+4) (S f).
End lin3e325_branch.

Module lin3e337_partial.
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e11_inv lin3e20_zone lin3e316_cross lin3e223_place lin3e227_relay lin3e259_block lin3e257_measured
 lin3e323_place lin3e323_base lin3e323_relay lin3e221_full lin3e221_place lin3e220_choice lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e36_resK
 lin3e325_branch lin3e334_value lin3e334_record lin3e337_keep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition CloseAt ka v A q (counts:nat->nat) (T:nat->list run->Prop) (U:list run->Prop) :=
 let d:=lowD ka v in let r:=currentR ka A q in
 forall ys tail, length ys=counts (q+1) -> valid_writes d ys -> Firstd d r ys ->
 T q tail -> U (runsZ (upperP ka) (paid_zone d r ys) tail).
Definition Saved n N l A Q (U:list run->Prop) dst :=
 let ka:=level n in let h:=indexAt A (Q+2) in let f:=waitingAt A (Q+2) in
 let k:=pairsAt A Q in
 ~enables ka (h+4) (S f) /\
 exists R, U R /\ PairInv n N (S (S k)) (S f) (Returned (countM ka (h+2) (S (2+f)))) l
    (frozenM ka (h+2) (S f) (emitted ka A Q) (den R 0inf)) dst.
Local Opaque balanceAt paid_zone valid_writes lin3e323_land.fresh_prefix lin3e257_gate.outR fits_before.
Theorem save_partial n N l v A Q (counts:nat->nat) T U c :
 let b:=counts Q in let j:=counts (Q+1) in
 let ka:=level n in let d:=lowD ka v in let r:=currentR ka A Q in
 2<=A -> 0<j<=b ->
 2*pairsAt A (Q+1)<=N -> fitsK ka (basePair ka (pairsAt A Q)+10) ->
 split_test ka (indexAt A (Q+2)) (waitingAt A (Q+2)) ->
 front_cost ka v A Q j -> CloseAt ka v A Q counts T U -> Keep n N l v A Q counts T c ->
 exists dst, c -[tm]->+ dst /\ Saved n N l A Q U dst.
Proof.
 intros b j ka d r B [P J] Enough F [A1 [A2 A3]] [Fit Toll] Save (xs & Rt & Len & V & R & Old & H).
 fold b in Len.
 set (i:=indexAt A Q) in *. set (t:=waitingAt A Q) in *. set (k:=pairsAt A Q) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (C:pairsAt A (Q+1)=fourMore k) by (unfold k,pairsAt,fourMore;lia).
 assert (I2:indexAt A (Q+2)=nextEight (nextEight i)) by (unfold i,indexAt,pairsAt,nextEight;lia).
 assert (T2:waitingAt A (Q+2)=twoExtra (twoExtra t)) by (unfold t,waitingAt,twoExtra;lia).
 rewrite I2,T2 in A1,A2. rewrite C in Enough.
 set (ys:=firstn j xs).
 assert (Y:length ys=j) by (unfold ys;rewrite firstn_length,Len,Nat.min_l;lia).
 destruct (keep_front d r xs j P V R) as [A0 B0]. fold ys in A0,B0.
 rewrite <-Y in Fit,Toll.
 destruct (bottom_place ka v ys r K A0 B0 Fit Toll) as (W & L & Next & Act).
 set (tail:=trailRuns (gapsOf (dP d) (skipn j xs)) Rt).
 assert (E:trailRuns (gapsOf (dP d) xs) Rt=trailRuns (gapsOf (dP d) ys) tail).
 { unfold tail,ys. rewrite <-split_trail. unfold gapsOf. rewrite <-map_app,firstn_skipn. reflexivity. }
 change (Relay n N k i t l (den (trailRuns (gapsOf (dP d) xs) Rt) 0inf) c) in H. rewrite E in H.
 assert (Step:upperStep ka i t (bare (dP d) ys) (paid_zone d r ys)).
 { intros a b0 _. specialize (Act (Z.of_N (bigToken a b0))). rewrite N2Z.id in Act. exact Act. }
 destruct (relay_value n N k i t _ l _ _ tail c Enough F (le_n _) A1 A2 Step H)
   as (dst & Run & End).
 exists dst. split;[exact Run|]. split;[exact A3|].
 exists (runsZ (upperP ka) (paid_zone d r ys) tail). split.
 - exact (Save ys tail Y A0 B0 Old).
 - unfold emitted. fold i t. rewrite I2,T2. exact End.
Qed.
End lin3e337_partial.

Module lin3e337_turn.
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e39_link lin3e11_inv lin3e20_zone lin3e257_gate lin3e316_cross lin3e223_cycle lin3e228_free
 lin3e223_place lin3e227_relay lin3e221_loop lin3e259_block lin3e257_measured lin3e323_land lin3e323_place lin3e323_base lin3e323_relay lin3e337_keep
 lin3e336_piece lin3e336_rows.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition Propagate ka v A q (counts:nat->nat) (T:nat->list run->Prop) :=
 let d:=lowD ka v in let r:=currentR ka A q in
 forall ys tail, length ys=counts (q+1) -> valid_writes d ys -> Firstd d r ys ->
 T q tail ->
 T (q+1) (leftover d (counts (q+1+1)) (fresh_prefix d r ys)
    (placed_run (dP d) (row_pay d r ys) tail)).
Local Opaque balanceAt paid_zone valid_writes fresh_prefix outR fits_before Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow
 N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc
 lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
Theorem keep_turn n N l v A Q (counts:nat->nat) T c :
 let b:=counts Q in let j:=counts (Q+1) in
 let ka:=level n in let d:=lowD ka v in let r:=currentR ka A Q in
 2<=A -> 0<j<=b -> budget n N A Q -> front_cost ka v A Q j ->
 Propagate ka v A Q counts T -> Keep n N l v A Q counts T c ->
 exists dst, c -[tm]->+ dst /\ Keep n N l v A (Q+1) counts T dst.
Proof.
 intros b j ka d r B [P J] [U [F G]] [Fit Toll] NextT (xs & Rt & Len & V & R & Old & H).
 fold b in Len.
 set (i:=indexAt A Q) in *. set (t:=waitingAt A Q) in *. set (k:=pairsAt A Q) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (C:pairsAt A (Q+1)=fourMore k) by (unfold k,pairsAt,fourMore;lia).
 assert (I1:indexAt A (Q+1)=nextEight i) by (unfold i,indexAt,pairsAt,nextEight;lia).
 assert (T1:waitingAt A (Q+1)=twoExtra t) by (unfold t,waitingAt,twoExtra;lia).
 replace (indexAt A (Q+2)) with (nextEight (nextEight i)) in G by (unfold i,indexAt,pairsAt,nextEight;lia).
 replace (waitingAt A (Q+2)) with (twoExtra (twoExtra t)) in G by (unfold t,waitingAt,twoExtra;lia).
 rewrite C in U.
 set (ys:=firstn j xs).
 assert (Y:length ys=j) by (unfold ys;rewrite firstn_length,Len,Nat.min_l;lia).
 destruct (keep_front d r xs j P V R) as [A0 B0]. fold ys in A0,B0.
 rewrite <-Y in Fit,Toll.
 destruct (bottom_place ka v ys r K A0 B0 Fit Toll) as (W & L & Next & Act).
 set (tail:=trailRuns (gapsOf (dP d) (skipn j xs)) Rt).
 assert (E:trailRuns (gapsOf (dP d) xs) Rt=trailRuns (gapsOf (dP d) ys) tail).
 { unfold tail,ys. rewrite <-split_trail. unfold gapsOf. rewrite <-map_app,firstn_skipn. reflexivity. }
 change (Relay n N k i t l (den (trailRuns (gapsOf (dP d) xs) Rt) 0inf) c) in H. rewrite E in H.
 assert (Step:upperStep ka i t (bare (dP d) ys) (paid_zone d r ys)).
 { intros a b0 _. specialize (Act (Z.of_N (bigToken a b0))). rewrite N2Z.id in Act. exact Act. }
 pose proof (proj1 (proj2 (proj2 (proj2 H)))) as Now.
 destruct (relay_step n N k i t _ l _ _ tail c U F (le_n _) G Step H)
   as (mid & dst & w & _ & Path & Run & End).
 exists dst. split;[exact (progress_trans _ _ _ _ Path Run)|].
 set (Rt':=placed_run (dP d) (row_pay d r ys) tail).
 change (Relay n N (fourMore k) (nextEight i) (twoExtra t) l (denZ (dP d) (paid_zone d r ys) tail) dst) in End.
 unfold denZ in End. rewrite detach in End.
 exists (fresh_prefix d r ys),Rt'. unfold currentR. rewrite C,I1,T1. fold ka.
 refine (conj (eq_trans L Y) (conj W (conj _ (conj (NextT ys tail Y A0 B0 Old) End)))).
 rewrite (next_value _ _ _ K Now). unfold scaleR,scG in Next. unfold r,currentR in Next. fold i t in Next. exact Next.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
End lin3e337_turn.

Module lin3e338_segment.
Import lin3e41_tow lin3e323_land lin3e111_item lin3e336_object lin3e336_rows lin3b2_rle lin3e11_inv lin3e336_piece lin3e336_front lin3e123_tg
 lin3e123_chk lin3e337_keep.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition SectionR xs R base :=
 exists its, den R 0inf = itemsV its (den base 0inf) /\ Forall2 inItB its (map toIt xs).
Lemma prepend P j R T base xs :
 StepRow P j R T -> SectionR xs T base -> SectionR (row_class P j::xs) R base.
Proof.
 intros (it & D & F) (its & A & B). exists (it::its).
 split; [rewrite D,A;destruct it;reflexivity|constructor;assumption].
Qed.
Lemma continue_with xs ys R T :
 SectionR xs R T -> rest_classes ys T -> rest_classes (xs++ys) R.
Proof.
 intros (a & D & F) (b & gs & g & E & H & J).
 exists (a++b),gs,g. split.
 - rewrite D,E,<-itemsV_app,app_assoc. reflexivity.
 - rewrite map_app. exact (conj (Forall2_app F H) J).
Qed.
Lemma keep_piece d r xs R j :
 let P:=dP d in
 1<=P -> length (row_gaps d r xs)=length xs ->
 marks_ok P (row_gaps d r xs) -> end_ok P (row_pay d r xs) ->
 StepRow P (length xs-j)
   (leftover d j (fresh_prefix d r xs) (placed_run P (row_pay d r xs) R)) R.
Proof.
 intros P B L M E.
 assert (H:marks_ok P (skipn j (row_gaps d r xs))).
 { unfold marks_ok in *. rewrite Forall_forall in M |- *. intros x X. apply M.
   rewrite <- (firstn_skipn j (row_gaps d r xs)). apply in_or_app. now right. }
 pose proof (piece _ _ _ R B H E) as W. rewrite length_skipn,L in W.
 unfold row_gaps,gapsOf in W. rewrite skipn_map in W. exact W.
Qed.
End lin3e338_segment.

Module lin3e338_stack.
Import lin3e259_block lin3e257_measured lin3e324_cost lin3e41_tow lin3e111_item lin3e336_object lin3e336_rows lin3e223_place lin3e336_piece
 lin3e221_start lin3e338_segment lin3e337_partial lin3e337_turn lin3e324_schedule lin3e323_stride.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tail5 base q R :=
 SectionR (repeat (row_class (upperP 5) 18) (q-196)) R base.
Definition six_classes := row_class (upperP 5) 11 :: repeat (row_class (upperP 5) 18) 5.
Definition all6 base R := SectionR six_classes R base.
Lemma empty_stack R : tail5 R 196 R.
Proof. exists (@nil lin3e111_item.item). split; [reflexivity|constructor]. Qed.
Lemma window5 q : 196<=q<201 ->
 prefix5 (q+1)=lineR (q-196) /\ prefix5 (q+1)-prefix5 (q+1+1)=18.
Proof. unfold prefix5,lineR. lia. Qed.
Local Opaque lineR prefix5 currentR lin3e316_cross.valid_writes Firstd upperP marks_ok end_ok row_gaps row_pay.
Lemma add_row base q : 196<=q<201 -> Propagate 5 3 8 q prefix5 (tail5 base).
Proof.
 intro H. unfold Propagate. cbv zeta. intros ys tail L V F T.
 destruct (window5 q H) as [A B].
 pose proof (six_rows (q-196) ys ltac:(clear -H;lia) (eq_trans L A)) as S1.
 cbv zeta in S1. replace (196+(q-196)) with q in S1 by (clear -H;lia).
 destruct (S1 V F) as (Len & M & E).
 pose proof (keep_piece (lowD 5 3) (currentR 5 8 q) ys tail (prefix5 (q+1+1)) row_positive Len M E) as W.
 rewrite L,B in W. unfold tail5. replace (q+1-196) with (S (q-196)) by (clear -H;lia).
 exact (prepend _ _ _ _ _ _ W T).
Qed.
Lemma rows_ready base q : 196<=q<196+5 ->
 ready_at 1 count5 3 8 prefix5 q /\ Propagate 5 3 8 q prefix5 (tail5 base).
Proof. intro H. exact (conj (range5 q H) (add_row base q H)). Qed.
Lemma final_row base : CloseAt 5 3 8 201 prefix5 (tail5 base) (all6 base).
Proof.
 unfold CloseAt. cbv zeta. intros ys tail L V F T.
 destruct (six_rows 5 ys ltac:(clear;lia) L V F) as (Len & M & E).
 pose proof (piece _ _ _ tail row_positive M E) as W.
 rewrite Len,L in W.
 change (upperP 5) with (dP (lowD 5 3)) in W.
 rewrite <-detach in W.
 exact (prepend _ _ _ _ _ _ W T).
Qed.
End lin3e338_stack.

Module lin3e340_pack.
Import lin3e331_unit lin3e336_object lin3e20_zone lin3e323_base lin3e123_chk lin3e123_tg lin3e336_piece lin3e336_rows lin3e336_front.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition labels P j := repeat (GBm 3 (2*Z.of_nat P+4) (2*Z.of_nat P+5)) j.
Definition mixed_class U P i j :=
 JOc (OAb (labels U i ++ (labels P j ++ [DBt 1 (N.of_nat P); DBt 0 1]))
   3 (2*Z.of_nat P+2) (2*Z.of_nat P+3)).
Lemma put_marks U xs gs ss : marks_ok U xs -> segsOK gs (map toSeg ss) ->
 segsOK (xs++gs) (map toSeg (labels U (length xs)++ss)).
Proof.
 intros H F. induction H as [|g xs M H IH];[exact F|].
 unfold labels in *. cbn [length repeat app map toSeg segsOK].
 exists g,(xs++gs). exact (conj eq_refl (conj M IH)).
Qed.
Lemma mixed_row U P xs ys g : 1<=P -> marks_ok U xs -> marks_ok P ys -> end_ok P g ->
 inItB (pack_row P (xs++ys) g) (toIt (mixed_class U P (length xs) (length ys))).
Proof.
 intros B X Y G. unfold pack_row,packA,mixed_class. cbn [toS toIt toOb inItB inOB].
 rewrite combined,explicit_gaps. split;[|exact G]. rewrite <- !app_assoc.
 apply put_marks;[exact X|]. rewrite app_assoc. exact (mark_segments ys P B Y).
Qed.
Lemma mixed_suffix U P xs ys g R zs :
 1<=P -> marks_ok U xs -> marks_ok P ys -> end_ok P g -> rest_classes zs R ->
 rest_classes (mixed_class U P (length xs) (length ys)::zs)
   (trailRuns xs (trailRuns ys (placed_run P g R))).
Proof.
 intros B X Y G (its & gs & h & A & F & H).
 exists (pack_row P (xs++ys) g::its),gs,h. split.
 - unfold placed_run. rewrite <- !split_trail,trailRuns_den.
   rewrite (packed_unit _ _ _ _ B), A. reflexivity.
 - split;[constructor;[exact (mixed_row U P xs ys g B X Y G)|exact F]|exact H].
Qed.
End lin3e340_pack.

Module lin3e342_mix.
Import lin3e336_object lin3e38_lvl lin3e223_place lin3e123_data lin3e340_pack lin3e340_item lin3e338_stack lin3e342_fold lin3e332_result.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition final_three := next119::tl old7.
Definition border := mixed_class (upperP 5) (PL 5 2) 3 15.
Definition after_word := six_classes++(border::final_three).
Lemma split_aligned : aligned 0%Z =
 known5 ++ (M 3 62792 62793 :: B 31395 3 125588 125589 :: after_word).
Proof.
 assert (N:N.of_nat (upperP 5)=62792%N) by (vm_compute;reflexivity).
 assert (Z1:Z.of_nat (upperP 5)=62792%Z) by lia.
 assert (N2:N.of_nat (PL 5 2)=251176%N) by (vm_compute;reflexivity).
 assert (Z2:Z.of_nat (PL 5 2)=251176%Z) by lia.
 unfold after_word,border,six_classes,row_class,mixed_class,labels.
 rewrite N,N2,Z1,Z2. reflexivity.
Qed.
Local Opaque lin3e339_middle.next_marks lin3e339_middle.next_pay lin3e339_entry.first_three lin3e340_dated.paid195 lin3e340_class.mark
 lin3e336_rows.marks_ok lin3e336_rows.end_ok lin3e316_place.behind.
End lin3e342_mix.

Module lin3e344_train.
Import lin3e331_unit lin3e0_fastphi lin3e38_lvl lin3e123_tg lin3e336_rows lin3e340_pack lin3e51_vseg lin3e336_object lin3e342_fold lin3e123_data
 lin3e123_chk.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition long_train p := [DBt (N.of_nat p) 1;DBt 1 (N.of_nat (p-1));DBt 0 1].
Lemma long_segments p : 1<=p ->
 segsOK ([(6*LpF p)%N]++expand (unit_segs p)) (map toSeg (long_train p)).
Proof.
 intro B. unfold long_train,unit_segs. cbn [map toSeg]. rewrite !Nat2N.id.
 change (N.to_nat 0) with 0. change (N.to_nat 1) with 1.
 cbn [segsOK]. exists (dsegN 1 (p-1)++dsegN 0 1).
 split.
 - cbn [expand exps dsegN]. rewrite !Nat.add_0_r,app_nil_r. reflexivity.
 - exists (dsegN 0 1). split; [reflexivity|]. exists ([]:list N). rewrite app_nil_r. split;reflexivity.
Qed.
Definition high_item U P i j :=
 A (labels U i ++ labels P j ++ long_train P) 1 (4*Z.of_nat P+8) (4*Z.of_nat P+9).
Definition end_high P a :=
 inGZ a (1%nat,(2^(4*Z.of_nat P+8))%Z,(2^(4*Z.of_nat P+9))%Z).
Lemma high_class U P xs ys a :
 1<=P -> marks_ok U xs -> marks_ok P ys -> end_high P a ->
 inItB (pack_row P (xs++ys) a) (toIt (high_item U P (length xs) (length ys))).
Proof.
 intros B M H E. unfold pack_row,packA,high_item,A. cbn [toS toIt toOb inItB inOB].
 rewrite combined,explicit_gaps. split;[|exact E]. rewrite <- !app_assoc.
 apply put_marks;[exact M|]. apply put_marks;[exact H|exact (long_segments P B)].
Qed.
Lemma identify119 : next119=high_item (PL 5 2) (PL 5 3) 10 6.
Proof.
 assert (P2:Z.of_nat (PL 5 2)=251176%Z) by (vm_compute;reflexivity).
 assert (P3:Z.of_nat (PL 5 3)=1004712%Z) by (vm_compute;reflexivity).
 assert (N3:N.of_nat (PL 5 3)=1004712%N) by lia.
 assert (N4:N.of_nat (PL 5 3-1)=1004711%N) by lia.
 unfold high_item,labels,long_train. rewrite P2,P3,N3,N4. reflexivity.
Qed.
End lin3e344_train.

Module lin3e344_word.
Import lin3e331_unit lin3e38_lvl lin3b2_rle lin3e20_zone lin3e323_base lin3e123_tg lin3e336_piece lin3e336_rows lin3e336_front lin3e340_item
 lin3e51_sweepv lin3e111_item lin3e336_object lin3e342_mix lin3e342_fold lin3e123_chk lin3e344_train lin3e17_ret lin3e77_real.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition frozen_high P b :=
 inGZ b (3%nat,(2^(8*Z.of_nat P+20))%Z,(2^(8*Z.of_nat P+21))%Z).
Definition high_word P := JOc (OBb (N.of_nat (2*P+3)) 3 (8*Z.of_nat P+20) (8*Z.of_nat P+21)).
Definition last_one := skipn 2 old7.
Lemma identify120 : final_three = next119 :: high_word (PL 5 3) :: last_one.
Proof.
 assert (P3:Z.of_nat (PL 5 3)=1004712%Z) by (vm_compute;reflexivity).
 assert (N3:N.of_nat (2*PL 5 3+3)=2009427%N) by lia.
 unfold final_three,high_word. rewrite P3,N3. reflexivity.
Qed.
Lemma den_word P b Rt :
 den (runsB P (Some b) Rt) 0inf=itemsV [XO (OB (2*P+3) b)] (den Rt 0inf).
Proof.
 unfold runsB. rewrite sRuns_den. cbn [den itemsV objsV].
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia).
 apply WOv_fzB. lia.
Qed.
Lemma put_word P b Rt zs :
 frozen_high P b -> rest_classes zs Rt ->
 rest_classes (high_word P::zs) (runsB P (Some b) Rt).
Proof.
 intros M (its & gs & g & D & F & H).
 exists (XO (OB (2*P+3) b)::its),gs,g. rewrite den_word,D.
 split;[reflexivity|]. split;[constructor;[split;[symmetry;apply Nat2N.id|exact M]|exact F]|exact H].
Qed.
Lemma put_train U P xs ys a R zs :
 1<=P -> marks_ok U xs -> marks_ok P ys -> end_high P a ->
 rest_classes zs R ->
 rest_classes (high_item U P (length xs) (length ys)::zs)
   (trailRuns xs (trailRuns ys (placed_run P a R))).
Proof.
 intros B X Y G (its & gs & h & A & F & H).
 exists (pack_row P (xs++ys) a::its),gs,h. split.
 - unfold placed_run. rewrite <- !split_trail,trailRuns_den.
   rewrite (packed_unit _ _ _ _ B), A. reflexivity.
 - split;[constructor;[exact (high_class U P xs ys a B X Y G)|exact F]|exact H].
Qed.
End lin3e344_word.

Module lin3e325_depth.
Import lin3e259_block lin3e323_relay lin3e221_loop lin3e36_resK lin3e325_branch.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition PartialReady n N v A (b:nat->nat) q :=
 let ka:=level n in
 0<b (q+1)<=b q /\
 2*pairsAt A (q+1)<=N /\ fitsK ka (basePair ka (pairsAt A q)+10) /\
 split_test ka (indexAt A (q+2)) (waitingAt A (q+2)) /\
 front_cost ka v A q (b (q+1)).
End lin3e325_depth.

Module lin3e325_five.
Import lin3e308_five lin3e325_depth lin3e324_schedule lin3e221_start String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA.
Lemma split5 : PartialReady 1 count5 3 8 prefix5 201.
Proof.
 destruct (schedule 201 ltac:(lia)) as [P B].
 destruct (space5 201 (le_n 201)) as [U F].
 destruct five_first_miss as (A & T & _ & M).
 exact (conj P (conj U (conj F (conj (conj (proj1 A) (conj T M)) B)))).
Qed.
End lin3e325_five.

Module lin3e337_stride.
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e323_stride lin3e255_depth lin3e337_keep lin3e337_turn lin3e318_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition KeepSpan p :=
 forall n N l v A (b:nat->nat) (D:nat->list run->Prop) Q c t,
 2<=A -> 0<t<=p ->
 (forall q, Q<=q<Q+t -> ready_at n N v A b q /\ Propagate (level n) v A q b D) ->
 Keep n N l v A Q b D c ->
 exists dst, c -[tm]->+ dst /\ Keep n N l v A (Q+t) b D dst.
Local Opaque Keep ready_at.
Lemma keep_one : KeepSpan 1.
Proof.
 intros n N l v A b D Q c t B T G R. assert (t=1) by lia. subst t.
 destruct (G Q ltac:(lia)) as [[P [U F]] A1].
 exact (keep_turn n N l v A Q b D c B P U F A1 R).
Qed.
Lemma keep_double p : 0<p -> KeepSpan p -> KeepSpan (p+p).
Proof.
 intros P Law n N l v A b D Q c t B T G R.
 destruct (le_dec t p) as [L|L].
 - exact (Law n N l v A b D Q c t B ltac:(lia) G R).
 - destruct (Law n N l v A b D Q c p B ltac:(lia) (fun q H=>G q ltac:(lia)) R)
    as (mid & M & F).
   destruct (Law n N l v A b D (Q+p) mid (t-p) B ltac:(lia) (fun q H=>G q ltac:(lia)) F)
    as (dst & J & E).
   replace (Q+p+(t-p)) with (Q+t) in E by lia.
   exists dst. exact (conj (progress_trans _ _ _ _ M J) E).
Qed.
Definition Tracking d := lin3e318_depth.DepthInv d /\ KeepSpan (turns d).
Theorem depth_successor d : 3<=d -> Tracking d -> Tracking (S d).
Proof.
 intros K [H R]. split;[exact (lin3e318_depth.depth_successor d K H)|].
 rewrite double_turns by exact K. apply keep_double;[unfold turns;pose proof (Nat.pow_nonzero 2 (d-3) ltac:(lia));lia|exact R].
Qed.
Theorem all_depths d : 3<=d -> Tracking d.
Proof.
 intro K. induction K.
 - exact (conj (lin3e318_depth.all_depths 3 (le_n 3)) keep_one).
 - exact (depth_successor _ K IHK).
Qed.
End lin3e337_stride.

Module lin3e337_depth.
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e221_full lin3e115_entry lin3e36_res lin3e36_resK lin3e94_trunc lin3e92_inv lin3e108_l1s lin3e37_lean
 lin3e259_block lin3e326_convert lin3e325_depth lin3e326_suffix lin3e323_stride lin3e255_depth lin3e334_record lin3e330_generate lin3e337_keep
 lin3e337_turn lin3e337_partial lin3e337_stride.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem keep_phase n N l A Q Z0 c nn :
 let ka:=level n in let h:=indexAt A (Q+2) in let f:=waitingAt A (Q+2) in
 let k:=S (S (pairsAt A Q)) in let a:=basePair ka k+2 in
 fitsK ka nn -> 4<=a<=nn -> mergeOK ka (h+2) (S f) ->
 Saved n N l A Q Z0 c ->
 exists R, Z0 R /\ (L6K ka<=start_gap ka h f)%N /\
 TrL ka a (S f) (start_gap ka h f) [] (start_runs ka h f (emitted ka A Q) R) (pending ka N k l) c.
Proof.
 intros ka h f k a F B [_ [V _]] [_ [R [D H]]].
 set (w:=emitted ka A Q) in *.
 pose proof (start_den ka h f w R) as E.
 fold ka h f k w in H. rewrite E in H.
 pose proof (proj1 H) as I. fold ka k in I.
 assert (X:i4K ka (basePair ka k)=h+2).
 { unfold i4K,basePair,h,indexAt,k,pairsAt in *. lia. }
 assert (V1:valOKh ka (i4K ka (basePair ka k)) (S f+1)).
 { rewrite X. clear -V. unfold valOKh in *. lia. }
 exists R. split; [exact D|].
 exact (pair_trail n N k (S f) _ l (start_runs ka h f w R) c nn F B (le_n_S _ _ (Nat.le_0_l f)) V1 H).
Qed.
Definition final_tail A Q (Z0:list run->Prop) ka nn h f i t ms l dst :=
 exists R, Z0 R /\ TrS ka nn (trlN t ms) (trlG ka (start_gap ka h f) ms)
 [] (generated ka h f i t ms (emitted ka A Q) R) (last_left ka nn l) dst.
Theorem keep_tail n N l A Q Z0 c nn a u t i ms :
 let ka:=level n in let h:=indexAt A (Q+2) in let f:=waitingAt A (Q+2) in
 let k:=S (S (pairsAt A Q)) in
 fitsK ka nn -> 4<=a -> a+2*u=nn -> length ms=u ->
 2*k+1=i0K ka+a -> N=2*k+2*u+1 -> i=i0K ka+(a-2) -> t=S f ->
 mergeOK ka (h+2) (S f) -> expOK i (t+1) ->
 (forall Gx, (L6K ka<=Gx)%N -> trlOK ka i t Gx ms) ->
 Saved n N l A Q Z0 c ->
 exists dst, c -[tm]->* dst /\ final_tail A Q Z0 ka nn h f i t ms l dst.
Proof.
 intros ka h f k F B U Len X Y I T M E Ok H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (C:basePair ka k+2=a) by (unfold basePair;lia).
 pose proof (keep_phase n N l A Q Z0 c nn F) as R. cbv zeta in R. fold ka k h f in R.
 rewrite C in R. destruct (R ltac:(clear -B U;lia) M H) as (Rt & D & Pay & Start).
 set (g:=start_gap ka h f) in *.
 rewrite (tail_pending ka N l k a u K X Y),U,<-Len,<-T in Start.
 rewrite <-Len in U.
 pose proof (trl_era ka nn K F ms a t g [] (start_runs ka h f (emitted ka A Q) Rt) (last_left ka nn l) c B ltac:(clear -U;lia)) as P.
 cbv zeta in P. rewrite <-I,U in P.
 destruct (P E (Ok g Pay) Start) as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists Rt. exact (conj D End).
Qed.
Definition SavedSpan d :=
 forall n N l v A (b:nat->nat) (D:nat->list run->Prop) (Z0:list run->Prop) Q c t,
 2<=A -> t<turns d ->
 (forall q, Q<=q<Q+t -> ready_at n N v A b q /\ Propagate (level n) v A q b D) ->
 PartialReady n N v A b (Q+t) -> CloseAt (level n) v A (Q+t) b D Z0 ->
 Keep n N l v A Q b D c ->
 exists dst, c -[tm]->+ dst /\ Saved n N l A (Q+t) Z0 dst.

Lemma save_span d : KeepSpan (turns d) -> SavedSpan d.
Proof.
 intros Law n N l v A b D Z0 Q c t B L R [J [U [F [T P]]]] C0 H.
 pose proof (fun x=>save_partial n N l v A (Q+t) b D Z0 x B J U F T P C0) as Step.
 destruct (Nat.eq_dec t 0) as [E|E].
 - subst t. rewrite Nat.add_0_r in Step |- *. exact (Step c H).
 - destruct (Law n N l v A b D Q c t B ltac:(lia) R H) as (mid & Run & M).
   destruct (Step mid M) as (dst & Path & End).
   exists dst. exact (conj (progress_trans _ _ _ _ Run Path) End).
Qed.
Definition SavedTail d :=
 forall n N l v A (b:nat->nat) (D:nat->list run->Prop) (Z0:list run->Prop) Q c z nn a u t i ms,
 let ka:=level n in let q:=Q+z in
 let h:=indexAt A (q+2) in let f:=waitingAt A (q+2) in
 let k:=S (S (pairsAt A q)) in
 2<=A -> z<turns d ->
 (forall r, Q<=r<Q+z -> ready_at n N v A b r /\ Propagate (level n) v A r b D) ->
 PartialReady n N v A b q -> CloseAt ka v A q b D Z0 ->
 fitsK ka nn -> 4<=a -> a+2*u=nn -> length ms=u ->
 2*k+1=i0K ka+a -> N=2*k+2*u+1 -> i=i0K ka+(a-2) -> t=S f ->
 expOK i (t+1) ->
 (forall Gx, (L6K ka<=Gx)%N -> trlOK ka i t Gx ms) ->
 Keep n N l v A Q b D c ->
 exists dst, c -[tm]->+ dst /\ final_tail A q Z0 ka nn h f i t ms l dst.
Lemma save_tail d : SavedSpan d -> SavedTail d.
Proof.
 intros Law n N l v A b D Z0 Q c z nn a u t i ms ka q h f k B W R J C0 F U L Len X Y I T E Ok H.
 destruct (Law n N l v A b D Z0 Q c z B W R J C0 H) as (mid & P & S1).
 destruct J as (_ & _ & _ & (_ & M & _) & _).
 destruct (keep_tail n N l A q Z0 mid nn a u t i ms F U L Len X Y I T M E Ok S1) as (dst & Run & End).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ P Run) End).
Qed.
Theorem tracked_depth d : 3<=d -> SavedTail d.
Proof. intro K. exact (save_tail d (save_span d (proj2 (lin3e337_stride.all_depths d K)))). Qed.
End lin3e337_depth.

Module lin3e339_small.
Import lin3e324_norm lin3e259_block lin3e257_measured lin3e316_cross lin3e41_tow lin3e38_sz lin3e38_lvl lin3e9_unit lin3e11_inv lin3e27_geo
 lin3e223_place lin3e123_tg lin3e27_cert lin3e336_prices lin3e336_class lin3e336_rows.
Local Open Scope nat_scope. Local Open Scope bool_scope. Local Open Scope Z_scope.
Lemma preceding k x r M j n :
 (n<=j+17)%nat -> r=lam2*x+k -> 0<=vL lam2 k x ->
 capL lam2 (vL lam2 k M) (vL lam2 k r) j ->
 capL lam2 (vL lam2 k M) (vL lam2 k x) n.
Proof.
 intros I E B H. assert (L:2<=lam2) by (unfold lam2;lia).
 apply (vL_aff lam2 L) in E. rewrite E in H.
 assert (P:0<=vL lam2 k M).
 { unfold capL in H.
   assert (U:0<=muL lam2^Z.of_nat j*(lam2*vL lam2 k x)).
   { apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg;unfold muL;lia|apply Z.mul_nonneg_nonneg;lia]. }
   apply (Z.mul_le_mono_pos_l _ _ (lam2^Z.of_nat j) ltac:(apply Z.pow_pos_nonneg;lia)).
   rewrite Z.mul_0_r. lia. }
 exact (capL_anti _ _ _ _ _ _ L (conj B (Z.le_refl _)) I
   (capL_dn _ L 17 (proj1 exp_lam2) (proj2 exp_lam2) _ _ j P H)).
Qed.
Lemma mark_at ka y : RegSz (upperP ka) -> Z.of_nat (upperP ka) mod 4=0 ->
 y mod 4=3 -> 0<=y<=5*sizeR ka ->
 inGZ (Z.to_N (KR (upperP ka)+4-3*y))
   (3%nat,2^(2*Z.of_nat (upperP ka)+4),2^(2*Z.of_nat (upperP ka)+5)).
Proof. exact (row_mark (upperP ka) y). Qed.
Local Opaque currentR valid_writes Firstd sizeR lin3e38_k2.kap2K upperP.
Lemma before196 xs :
 let d:=lowD 5 3 in let r:=currentR 5 8 196 in
 valid_writes d xs -> Firstd d r xs -> (length xs<=118)%nat ->
 marks_ok (upperP 5) (gapsOf (upperP 5) xs).
Proof.
 intros d r (Res & Range & G & V) (_ & _ & E) Len.
 destruct xs as [|z zs]; [constructor|].
 destruct (row_prices 0 ltac:(lia)) as [H _].
 pose proof (preceding (dkap d) z r (5*sizeR 5) 100 (length zs)
    ltac:(clear -Len;cbn [length] in Len;lia) E (Forall_inv V) H) as C.
 pose proof (geoL_cap lam2 ltac:(unfold lam2;lia) (dkap d) zs z _ G (Forall_inv V) C) as Cap.
 destruct res5 as (P & Lo & W). fold d in Lo,W,P.
 unfold marks_ok,gapsOf. apply Forall_forall. intros g M. apply in_map_iff in M.
 destruct M as [y [<- Y]]. rewrite Forall_forall in Res,Range,Cap.
 refine (mark_at 5 y (regPL 5 1 ltac:(clear;lia)) P (W _ (Res _ Y)) _).
 split;[exact (Z.le_trans _ _ _ Lo (proj1 (Range _ Y)))|].
 specialize (Cap y Y). change (vL lam2 (dkap d) y<=vL lam2 (dkap d) (5*sizeR 5)) in Cap.
 clear -Cap. unfold vL,lam2 in Cap. lia.
Qed.
End lin3e339_small.

Module lin3e341_stored.
Import lin3e41_tow lin3e38_up lin3e38_sz lin3e268_profile String lin3e288_class lin3e336_rows lin3e38_lvl lin3e336_class lin3e40_w4 lin3e9_inv
 lin3e11_inv.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma stored_marks d st :
 RegSz (dP d) -> residues d -> LvD d -> InvLd d st ->
 marks_ok (dP d) (gapsOf (dP d) (rsOf st)).
Proof.
 intros R (P & Lo & W) D ((Res & B & _) & _).
 pose proof (max_width d D) as M.
 unfold marks_ok,gapsOf. rewrite Forall_forall in Res,B |- *.
 intros g H. apply in_map_iff in H. destruct H as [y [<- Y]].
 apply row_mark;[exact R|exact P|exact (W y (Res y Y))|].
 specialize (B y Y). clear -B M Lo. lia.
Qed.
Definition high5 := higher 5 14 15 0 0.
Lemma high_res : residues high5.
Proof.
 split;[change (Z.of_nat (PL 5 3) mod 4=0);vm_compute;reflexivity|].
 split;[apply N2Z.is_nonneg|].
 change (forall y,y mod mZ 14=c4h 5 -> y mod 4=3).
 intros y E. rewrite <- (mod_mZ_4 14 y),E. exact (c4h_m4 5 ltac:(clear;lia)).
Qed.
Lemma trim_marks P xs j : marks_ok P (gapsOf P xs) ->
 marks_ok P (gapsOf P (skipn j xs)).
Proof.
 unfold marks_ok,gapsOf. rewrite <-skipn_map. intro H.
 match type of H with Forall _ ?ys => rewrite <- (firstn_skipn j ys) in H end.
 rewrite Forall_app in H. exact (proj2 H).
Qed.
End lin3e341_stored.

Module lin3e343_before.
Import lin3e221_start lin3e259_block lin3e283_live lin3e263_age lin3e288_table lin3e283_test lin3e310_payment lin3e310_span lin3e312_charge
 lin3e312_cycle lin3e312_root lin3e307_dates lin3e289_level lin3e268_profile lin3e255_run lin3e288_profile lin3e288_higher lin3e312_cut String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e319_cut lin3e312_test lin3e309_factors.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition top191 top := output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 47.
Definition ask191 := higher 5 14 15 0 1.
Local Opaque currentR DatedInv lin3e228_loop.window lin3e284_flow.fields output block_prices local_price root_value canPay lin3e137_cnt.cntA.
Lemma num144 : cycle_at 1 1 2=144. Proof. reflexivity. Qed.
Theorem before191 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp5 144 top c ->
 canPay stack5 ask191 stamp5 191 (currentR 5 8 191) (top191 top) /\
 exists dst, c -[L3]->+ dst /\ DatedInv 1 count5 l Rt stack5 8 stamp5 191 (top191 top) dst.
Proof.
 intro T.
 assert (G:uniform 2 (standard 5 3 3 0)) by (intros i H;exact (three_rows_five i (le_S _ _ H))).
 assert (Good:block_prices 5 8 1 1 144 47) by (apply five_cutoff;lia).
 assert (Good2:block_prices 5 8 1 1 144 48) by (apply five_cutoff;lia).
 split.
 2:{ pose proof (cycle_prefix 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 47
   (le_n 5) ltac:(clear;lia) ltac:(clear;change (0<47<64);lia) G Good T) as C.
   rewrite num144 in C. unfold top191. exact (proj2 C). }
 destruct (dated_start _ _ _ _ _ _ _ _ _ _ T) as [E H].
 assert (B:local_price 5 0 (established 8 1 1) 144 (root_value 5 8 144) 48).
 { rewrite weight_zero. apply five_first. lia. }
 pose proof (proj1 (root_local 5 3 8 1 144 48 ltac:(clear;lia)) B) as Fit.
 pose proof (proj1 (root_block 1 true 8 144 48 3 1 1 ltac:(clear;lia) E H
    ltac:(clear;lia) (or_intror (le_n 5)) Fit)) as W.
 pose proof (window_shrink _ _ _ _ (47-1+2) W ltac:(clear;lia) ltac:(clear;lia)) as W0.
 destruct (cycle_payments 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 47
    ltac:(clear;lia) ltac:(clear;change (47<64);lia) G W0 T) as [_ O].
 destruct (cycle_payments 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 48
    ltac:(clear;lia) ltac:(clear;change (48<64);lia) G W T) as [I0 _].
 pose proof (proj2 I0 Good2 47 (le_n 48)) as P.
 rewrite (O Good) in P. rewrite num144 in P. unfold top191. exact P.
Qed.
End lin3e343_before.

Module lin3e345_rate.
Import lin3b1_jump lin3e9_unit lin3e27_merge lin3e38_lvk lin3e38_sz.
Local Open Scope Z_scope.
Lemma tighter n : RegSz n ->
 let a:=4^Z.of_nat n in
 270*(a*a)<=PEc (S n) (KR n) true<=300*(a*a).
Proof.
 intros R a. pose proof (proj1 R) as N0.
 pose proof (A_big _ R) as A. pose proof (L_A _ R) as L.
 pose proof (lin3e38_lvk.p4_lin n ltac:(lia)) as B.
 pose proof (lin3e17_law.cK_closed n) as C.
 assert (D:4*4^Z.of_nat (2*S n-3)=a*a).
 { unfold a. change 4 with (4^1) at 1. rewrite <- !Z.pow_add_r by lia. f_equal. lia. }
 assert (E:16^Z.of_nat (S n)=16*(a*a)).
 { unfold a. change 16 with (4*4) at 1. rewrite Z.pow_mul_l,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 rewrite E,Nat2Z.inj_succ,Z.pow_succ_r in C by lia.
 unfold PEc. replace (S n-1)%nat with n by lia. rewrite (KR_R _ R),(Cw_R _ R).
 change (Z.of_nat (hdd true)) with 0. fold a in A,L,B,C |- *.
 assert (M:16*(a*a)-a/2*a<=a*(24*Z.of_N (LpN n)-9*Z.of_nat n-4+
    (-12*Z.of_N (LpN n)-3*Z.of_nat n-16))<=16*(a*a)) by (clear -A L B;nia).
 assert (J:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 lia.
Qed.
End lin3e345_rate.

Module lin3e345_cost.
Import lin3b1_jump lin3e9_unit lin3e27_merge lin3e227_upper lin3e38_sz lin3e39_sz lin3e229_hit lin3e42_fast lin3e340_fee lin3e105_skel lin3e345_rate
 lin3e344_train lin3e123_tg lin3e38_lvk.
Local Open Scope Z_scope.
Lemma cost_band a p l e b c g :
 1000000<=a -> 0<=100*p<=a -> 3*l=4*a-1 -> 270*(a*a)<=e<=300*(a*a) ->
 0<=b -> 0<=c -> 4*b<=a -> 4*c<=a ->
 g=(128*a+1)*b+e-24*l+23*p+46+4*c ->
 256*(a*a)<=g<2*(256*(a*a)).
Proof. intros. nia. Qed.
Lemma end_band P b c g :
 RegA P -> Z.of_nat P mod 4=0 -> b mod 4=3 ->
 0<=b -> 0<=c -> 4*b<=4^Z.of_nat P -> 4*c<=4^Z.of_nat P ->
 Z.of_N g=hitCost P b c -> end_high P g.
Proof.
 intros R H I B C J K G.
 pose proof (proj1 R) as U. pose proof (proj1 U) as W.
 unfold hitCost,tollL in G. rewrite (UK_R _ U) in G.
 pose proof (OGPE_R _ U) as D.
 pose proof (charge_mod _ R) as V.
 assert (Eq:Z.of_N g=(128*4^Z.of_nat P+1)*b+PEc (S P) (KR P) true-24*Z.of_N (LpN P)+23*Z.of_nat P+46+4*c).
 { rewrite G. clear -D U. assert (O:OGc (S P) (KR P) true = 8*Z.of_N (LpN P)+11*Z.of_nat P+42+PEc (S P) (KR P) true) by lia. rewrite O,(KR_R _ U). ring. }
 pose proof (cost_band _ (Z.of_nat P) _ _ b c (Z.of_N g)
   (lin3e38_sz.A_big _ U) (conj (Z.mul_nonneg_nonneg 100 (Z.of_nat P) ltac:(lia) (Nat2Z.is_nonneg P))
      (lin3e38_lvk.p4_lin P ltac:(lia))) (L_A _ U) (tighter _ U) B C J K Eq) as F.
 assert (M:Z.of_N g mod 4=1) by (clear -H I Eq V;lia).
 assert (T:256*(4^Z.of_nat P*4^Z.of_nat P)=2^(4*Z.of_nat P+8)).
 { rewrite <- Z.pow_add_r by (clear - W;lia). change 256 with (2^8). change 4 with (2^2) at 1.
   rewrite <- Z.pow_mul_r,<-Z.pow_add_r by (clear - H W;lia). f_equal. clear;lia. }
 unfold end_high,inGZ,rN. rewrite T in F.
 replace (4*Z.of_nat P+9) with (4*Z.of_nat P+8+1) by lia.
 rewrite (Z.pow_add_r 2 _ 1) by (clear - H W;lia). change (2^1) with 2. split;clear -M F;lia.
Qed.
End lin3e345_cost.

Module lin3e345_slot.
Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e259_shape lin3e228_free lin3e258_scale String lin3e287_single lin3e257_peak
 lin3e257_link.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque InvLd Firstd.
Lemma open_slot d s r :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 hasSpace s -> sizeTest d (r,brief s)<=dM d ->
 exists t, InvLd d t /\ Firstd d (scaleR d r) (rsOf t) /\ brief t=localNext d r (brief s).
Proof.
 intros D K H F A P.
 pose proof P as M. unfold sizeTest in M. cbn [snd fst] in M. rewrite marker_brief in M.
 pose proof (proj2 (scalar_room d s r D H F) M) as C.
 assert (T:TInv [d] [s]) by exact (conj H (conj I I)).
 destruct (after_tick d [] s [] r _ (conj D (conj I I)) T F
     (slot_tick _ _ _ _ _ A C)) as [X [y [t [E W]]]].
 injection E as <- <-.
 exists (slot d r s). exact (conj (proj1 X)
   (conj (scaled_first d s r _ D K H F W) (slot_next d s r D H F A))).
Qed.
End lin3e345_slot.

Module lin3e345_three.
Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e257_counts lin3e228_free lin3e258_scale String lin3e288_class lin3e289_part
 lin3e257_peak lin3e257_forget lin3e345_slot.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma earlier_slot s : (phaseR (brief s)<3)%nat -> hasSpace s.
Proof. destruct s as [[[xs G] [g|]] [h|]];[exact (fun H=>Nat.lt_irrefl 3 H)|exact (fun _=>I)..]. Qed.
Local Opaque sizeTest scaleR valid_exit InvLd Firstd.
Lemma exits_three d r s :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 phaseR (brief s)=0%nat -> maximum d 3 r (brief s) ->
 valid_exit d (sizeTest d (atR d 1 (r,brief s))) /\
 valid_exit d (sizeTest d (atR d 2 (r,brief s))).
Proof.
 intros L K H R A M.
 pose proof (earlier _ _ _ _ L (input_nonneg _ _ _ L H R) M) as Y.
 destruct (open_slot _ _ _ L K H R (earlier_slot s ltac:(rewrite A;lia)) (Y O ltac:(lia)))
    as (s1 & H1 & R1 & E1).
 assert (J:atR d 1 (r,brief s)=(scaleR d r,brief s1)) by (rewrite E1;reflexivity).
 assert (P:hasSpace s1).
 { apply earlier_slot. rewrite E1. destruct (brief s) as [[[n G] [g|]] [h|]];try discriminate.
   change (1<3)%nat;lia. }
 pose proof (Y 1%nat ltac:(lia)) as W. rewrite J in W.
 split;[rewrite J;exact (valid_size _ _ _ L H1 R1 W)|].
 destruct (open_slot _ _ _ L K H1 R1 P W) as (s2 & H2 & R2 & E2).
 assert (U:atR d 2 (r,brief s)=(scaleR d (scaleR d r),brief s2)) by (rewrite E2,E1;reflexivity).
 pose proof (Y 2%nat ltac:(lia)) as Z0. rewrite U in Z0 |- *.
 exact (valid_size _ _ _ L H2 R2 Z0).
Qed.
End lin3e345_three.
