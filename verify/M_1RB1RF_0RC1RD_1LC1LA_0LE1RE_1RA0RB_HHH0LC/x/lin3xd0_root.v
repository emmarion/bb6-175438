From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e267_class lin3e288_reserve lin3e34_tr lin3e38_lvl lin3e41_fin lin3e41_tow lin3e512_turn lin3e514_deficit lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_head lin3e672_lean lin3e716_iter lin3e716_rear lin3e722_price lin3e729_slots lin3e776_enough lin3e93_sweep lin3e9_inv lin3e9_unit lin3f27_fold lin3f27_link lin3h05_origin lin3h07_young lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_pay lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h51_adm lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3h99_price lin3i38_root lin3x03_mid lin3x03_quiet lin3x03_root lin3x03_site lin3x08_ready lin3x10_leanroot lin3x10_root lin3xd0_contact lin3xd0_row lin3xd0_scan.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation prefixAt := lin3e664_head.prefixAt.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation kept := lin3e716_rear.kept.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootReady := lin3x08_ready.rootReady.
Local Notation walks := lin3e672_lean.walks.
Local Notation firstOverL := lin3h68_root.firstOverL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lowD3 k := (lin3e257_measured.lowD k 3).
Local Notation bump := lin3i38_root.bump.
Local Open Scope nat_scope.
Local Notation passGaps := lin3e594_prefix.passGaps.
Definition contactX (n m:nat) : Z := let C:=lin3x03_mid.cutDate m 3 in valueAt (lowD3 (level n)) (@lin3h15_e504_hist.due true (level n) 0) C (markerAt 2 C).
Definition feeG (n m:nat) : N := @lin3h16_e507_seq.fee true (level n) (2*m+4+2).
Definition wordG (n m:nat) : N := @lin3h16_e512_turn.far true (level n) (2*m+4+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4)).
Definition shortRear (n m:nat) (ws:list lin3f27_fold.rowD) (X:list run) : list run :=
 lin3xd0_row.shortB (upperP (level n)) (contactX n m) (feeG n m) (runsB (upperP (level n)) (Some (wordG n m)) (rowsRuns ws X)).
Definition shortRootAt (n m:nat) : Prop :=
 let ka:=level n in let C:=lin3x03_mid.cutDate m 3 in
 (forall Q,Q<C -> @lin3h17_e546_gate.rootLimit true ka Q) /\ ~ @lin3h17_e546_gate.rootLimit true ka C /\
 lin3xd0_contact.shortBand (upperP ka) (contactX n m) /\ (contactX n m<=lin3e9_unit.AP (upperP ka))%Z /\ S C<lastTurnL ka.
Section Short.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Local Notation CR := (2*(DL+2)+3).
Local Notation row := (@lin3h16_e512_turn.lastRow true ka (DL+2) (rfd DL)).
Local Notation d0 := (lowD3 ka).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation fee := (@lin3h16_e507_seq.fee true ka (DL+2)).
Local Notation word := (@lin3h16_e512_turn.far true ka (DL+2) (rfd DL)).
Local Notation xC := (valueAt d0 r0 CR (S (S (DL+2)))).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<CR -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Over : ~ @lin3h17_e546_gate.rootLimit true ka CR.
Lemma short_over : firstOverL true ka CR.
Proof. split;[intros q Hq;exact (Lim q Hq)|exact Over]. Qed.
Lemma short_mark : markerAt 2 CR=S (S (DL+2)) /\ S CR/2=S (S (DL+2)).
Proof.
 split;unfold lin3e259_index.markerAt;symmetry;[apply (Nat.div_unique _ 2 _ 0)|apply (Nat.div_unique _ 2 _ 0)];clear;lia.
Qed.
Lemma short_row3 : @lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) 3=row.
Proof.
 unfold lin3h16_e512_turn.lastRow. cbn [lin3x03_quiet.quietRow].
 replace (S (S (2*(DL+2)))) with (2*(DL+2)+2) by (clear;lia). replace (S (2*(DL+2))) with (2*(DL+2)+1) by (clear;lia). reflexivity.
Qed.
Lemma short_digit : (xC mod lin3e9_inv.mZ (dh d0)=dc d0)%Z.
Proof.
 rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
 pose proof (lin3h70_root.bottom_ageL true ka CR K short_over) as Age.
 exact (proj2 (@lin3h15_e504_class.marker_class true ka (S CR) (S (S (DL+2))) ltac:(clear - K;lia) ltac:(clear;lia)) ltac:(clear - Age;lia)).
Qed.
Lemma short_pay v j : 2<=v -> v<CR -> j=markerAt 2 v -> lin3e722_price.earlyPrice up (@lin3h15_e505_pay.exitPay true ka v j).
Proof. intros L U ->. exact (lin3h99_price.early_gen ka v K L (Lim v U)). Qed.
Lemma short_fee : lin3e776_enough.enoughSlot up fee.
Proof.
 pose proof (short_pay (2*(DL+2)+1) (S (DL+2)) ltac:(clear;lia) ltac:(clear;lia)
   ltac:(unfold lin3e259_index.markerAt;apply (Nat.div_unique _ 2 _ 0);clear;lia)) as B.
 pose proof (short_pay (2*(DL+2)+2) (S (DL+2)) ltac:(clear;lia) ltac:(clear;lia)
   ltac:(unfold lin3e259_index.markerAt;apply (Nat.div_unique _ 2 _ 1);clear;lia)) as C.
 exact (lin3e776_enough.fee_enough up _ _ (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia)) (proj1 B) (proj1 C)).
Qed.
Theorem short_contact (T:list run) (post:list lev) :
 lin3xd0_contact.shortBand up xC -> (xC<=lin3e9_unit.AP up)%Z ->
 let R:=runsB up (Some word) (runsZ (Pnx up) post T) in
 lin3x10_root.contactAt n CR (lin3xd0_row.shortB up xC fee R) R
  [(passGaps d0 r0 CR (S (S (DL+2)))++[lin3e525_tick.sixGap up],Some fee,None)].
Proof.
 intros Band Cap R. destruct short_mark as (M1 & M2).
 pose proof (lin3xd0_scan.short_scanL true ka CR K short_over
  ltac:(replace CR with (1+(DL+3)*2) by (clear;lia);rewrite Nat.Div0.mod_add;reflexivity)) as Sc. cbv zeta in Sc.
 rewrite M1 in Sc. destruct (Sc Cap) as (Scan & LP & RL & New). clear Sc.
 pose proof (lin3xd0_row.short_row ka 3 _ _ fee R ltac:(clear - K;lia) Scan) as Wk. cbv zeta in Wk. rewrite LP,RL in Wk.
 specialize (Wk short_digit Band short_fee).
 eexists. eexists. split.
 - rewrite <-(lin3h70_root.bottom_cashL true ka CR) by (clear - K;lia). exact Wk.
 - split;rewrite M2;[exact New|]. reflexivity.
Qed.
End Short.
Theorem short_refusal n m : 7<=level n -> level n<=16*m+43 -> shortRootAt n m ->
 (forall Q,Q<lin3x03_mid.cutDate m 3 -> lin3h05_origin.roomAtO true n Q) ->
 lin3x10_leanroot.rootPartG n m (lin3x03_mid.cutDate m 3) (shortRear n m).
Proof.
 intros K HD (Lim & Over & Band & Cap & Late) Room FbN ws X c (T1 & post1 & Fr & Y & W2).
 destruct (lin3x03_root.root_quietC n m 3 ltac:(clear;lia) HD K Lim Room FbN T1 post1 c Y Fr) as (c1 & R1 & (Far & _ & _ & _)).
 rewrite (short_row3 n m) in Far. rewrite (lin3h16_e512_turn.last_shape (level n) (2*m+4+2)) in Far.
 assert (EC:lin3x03_mid.cutDate m 3=2*(2*m+4+2)+3) by (unfold lin3x03_mid.cutDate;clear;lia).
 assert (Lim':forall Q,Q<2*(2*m+4+2)+3 -> @lin3h17_e546_gate.rootLimit true (level n) Q) by (rewrite <-EC;exact Lim).
 assert (Over':~ @lin3h17_e546_gate.rootLimit true (level n) (2*(2*m+4+2)+3)) by (rewrite <-EC;exact Over).
 assert (EX:contactX n m=valueAt (lowD3 (level n)) (@lin3h15_e504_hist.due true (level n) 0) (2*(2*m+4+2)+3) (S (S (2*m+4+2)))).
 { unfold contactX. cbv zeta. rewrite EC,(proj1 (short_mark m)). reflexivity. }
 rewrite EX in Band,Cap.
 pose proof (short_contact n m K Lim' Over' T1 post1 Band Cap) as Ct. cbv zeta in Ct.
 assert (W1:lin3e594_prefix.saved (lowD3 (level n)) (@lin3h15_e504_hist.due true (level n) 0) (2*(2*m+4+2)+3) (S (S (2*m+4+2)))=
   @lin3h15_e504_class.writes true (level n) (2*(2*m+4+2)+3) (S (S (2*m+4+2)))) by (apply lin3h90_root.bottom_writesL;[clear - K;lia|clear;lia]).
 assert (FL:lin3h68_root.firstOverL true (level n) (lin3x03_mid.cutDate m 3)) by (split;[exact Lim|exact Over]).
 pose proof (lin3x10_root.ready_any n (lin3x03_mid.cutDate m 3) K FL Late) as Rd.
 pose proof (lin3x03_site.date_early n (lin3x03_mid.cutDate m 3) K Lim Over) as Early.
 rewrite EC in Rd,Early |- *.
 match type of Ct with lin3x10_root.contactAt _ _ _ ?R ?z => assert (Fr1:freeAtT n FbN R (2*(2*m+4+2)+3) z c1) end.
 { refine (lin3x03_site.free_split n FbN T1 _ _ c1 _ _ Far _). unfold passGaps,lin3e594_prefix.passGaps. rewrite W1. reflexivity. }
 destruct (lin3x10_root.over_refusal n (2*(2*m+4+2)+3) _ K Rd FbN _ _ c1 Early Fr1 Ct) as (dst & R2 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ R2))|].
 unfold shortRear. rewrite EX. rewrite W2 in At. exact At.
Qed.
Lemma short_ready n m : 7<=level n -> shortRootAt n m -> lin3x10_root.overReady n (lin3x03_mid.cutDate m 3).
Proof.
 intros K (Lim & Over & _ & _ & Late). exact (lin3x10_root.ready_any n _ K (conj Lim Over) Late).
Qed.
