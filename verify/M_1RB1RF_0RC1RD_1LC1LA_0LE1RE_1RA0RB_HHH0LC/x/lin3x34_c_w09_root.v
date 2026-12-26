From BusyCoq Require Individual62.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e41_fin lin3e41_tow lin3e570_ready lin3e570_row lin3e570_slots lin3e584_row lin3e630_seed lin3e739_lower lin3e739_pay lin3f27_fold lin3h17_e512_turn lin3h18_touch lin3h22_values lin3h53_stack lin3i25_sizes lin3i27_grow lin3i31_tower lin3i34_ten lin3i35_chain lin3i38_root lin3i41_eleven lin3i41_zone lin3v20_mid lin3w09_root lin3x03_mid lin3x17_row lin3x21_open lin3x21_size lin3x34_c_h50_bridge lin3x34_c_i37_inst lin3x34_c_i41_zone lin3x34_c_x03_v_i41_tenc lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h17_e512_turn lin3h18_touch lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Open Scope nat_scope.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation rowP := lin3i25_sizes.rowP.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation profile := lin3e584_row.profile.
Local Notation liftsAt ka := (lin3x34_cap.anyLifts ka).
Local Notation liftP := lin3f27_fold.liftP.
From L3 Require Import lin3v20_mid lin3w09_root.
Unset Lia Cache.
Unset Nia Cache.
Theorem line_midR n m CR v0 j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (ws:list lin3f27_fold.rowD) :
 9<=level n<=166 -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (level n) j -> liftsAt (level n) ->
 midOrbitR n m j lc lt qs hc P g ws -> rootPart n m CR v0 ->
 lin3x03_mid.lineMidV n CR v0 j (midRows lt qs ws).
Proof.
 intros K J Cert Lf (Sh & Al & EP0 & EP & Ln & Tp & Vis & Tie & Lim & Room & Cuts) RP.
 unfold lin3x03_mid.lineMidV.
 intros FbN kd v c Start He1 He2 Ten.
 set (C:=Pnx (lin3e223_place.upperP (level n))) in *. set (M:=level n-6) in *.
 set (T:=dP (profile (level n) (S (level n-7)))) in *. set (Cc:=Pnx T) in *.
 set (d2:=lin3e41_fin.d3K (level n) j j 0) in *.
 set (ff:=dscG (level n) (S (level n-6))) in *.
 destruct (lin3i41_zone.ten_startNF n d2 (dscG (level n)) FbN (level n-6) kd _ c lc lt qs hc P g _ Ten Sh Al (Vis FbN) Tie (le_n _) Tp)
   as (R & v' & w & t & mid & Run1 & St & Far & Rs & AT & VF).
 assert (EA:lin3h18_touch.callAmount (level n) (2*m+4) (@lin3h17_e512_turn.refund true (level n) (2*m+4-2))=rowIn d2 (@lin3h22_values.amountAt true (level n) 0) m).
 { apply (lin3x34_c_i37_inst.call_amount (level n) j j 0 m ltac:(clear - K;lia)). apply Lim. clear. lia. }
 pose proof (lin3x21_size.cut_ten _ _ _ _ _ _ _ _ Cuts) as M10. pose proof (lin3x21_size.top_ten _ _ _ _ _ _ Al Ln) as H10.
 destruct (to_callEnd n m ltac:(clear - K;lia) ltac:(clear - K M10;lia) Lim Room d2 _ _ _ FbN R t mid ws Cuts EA ltac:(clear - K H10;lia) St)
   as (c0' & Run2a & CE).
 destruct (RP FbN _ _ c0' CE) as (c1 & Run2b & Ref). pose proof (progress_evstep_trans _ _ _ _ Run2a Run2b) as Run2.
 fold C in Ref. rewrite EP0 in Ref.
 destruct (tie_present lt qs P g hc t w Tie Rs) as (Pall & Sk & TE).
 pose proof (lin3x34_c_x03_v_i41_tenc.rects_ten n j j 0 j K J Cert Lf (level n-6) (le_n _)) as Rc.
 fold d2 ff in Rc. unfold lin3i35_chain.UfN,lin3i35_chain.KfN in Rc. rewrite Nat.sub_diag in Rc.
 change (13*4^0-4) with 9 in Rc. change (7*4^0-3) with 4 in Rc.
 pose proof (eq_sym (lin3i27_grow.baseT_low n d2 (dscG (level n)) (S (level n-6)))) as E0.
 revert Rc E0 AT VF.
 generalize (lin3i27_grow.baseT n d2 (dscG (level n)) (S (level n-6))).
 generalize (lin3e570_ready.childClock (lin3i27_grow.lowD d2 (dscG (level n)) (S (level n-6))) (lin3i27_grow.lowR n d2 (dscG (level n)) (S (level n-6)))).
 match goal with |- context[rowRect ff ?W _ _ _] => generalize W end.
 intros W x r Rc E0 AT VF.
 pose proof (proj1 (proj2 Rc)) as RA.
 pose proof (lin3x34_c_i41_zone.pair_row ff W x 9 4 Rc (lin3i41_zone.res_row (level n) (level n-6) ltac:(clear - K;lia))
   (lin3i41_zone.mod_row (level n) (S (level n-6))) r w E0 (le_n _) (le_n _) VF) as PR.
 pose proof (lin3i41_eleven.eleven_word ff r v' w RA AT PR) as EW.
 unfold lin3i41_eleven.elevenWord in EW. cbv zeta in EW.
 destruct EW as (Ew & Len & L128 & Gs & Yb & Yr & Chk & Wb & Wr & NS & _).
 assert (FF:lin3e630_seed.fourFund ff r 3).
 { split.
   - intros i Hi. rewrite <-E0. apply (lin3x34_c_h50_bridge.rect_fund _ W _ _ _ Rc i);[clear - Hi;lia|].
     pose proof (Nat.Div0.div_le_mono i 6 2 ltac:(clear - Hi;lia)) as Hd. change (6/2) with 3 in Hd. clear - Hd. lia.
   - rewrite <-E0. exact (proj1 (lin3x34_c_h50_bridge.rect_hit _ W _ _ _ Rc 1 ltac:(clear;lia) ltac:(clear;lia))). }
 assert (ET:dP ff=T) by exact (top_scale (level n) ltac:(clear - K;lia)).
 assert (ES:dP ff=rowP C (S (S M))) by exact (lin3i34_ten.dsc_size (level n) (S (level n-6))).
 assert (EC:rowP C (S (S (S M)))=Pnx (dP ff)) by (rewrite ES;reflexivity).
 destruct Far as (sk & pk & tt & rho & KC & Hr & PB & Suf).
 fold C M in PB,Suf. rewrite EC in PB,Suf. rewrite EC in He2. rewrite <-ES in He1.
 destruct (far_window kd sk pk tt _ (Pnx (dP ff)) rho KC) as (NS' & Pw).
 assert (Band:lin3e739_pay.looseBand (Pnx (dP ff))
   (Z.to_N (lin3e570_slots.sentAt ff r 3 (N.of_nat v')-lin3e227_upper.tollL (Pnx (dP ff))))).
 { refine (lin3e739_lower.paid_loose ff r 3 v' pk RA _ PB FF NS).
   clear - KC He1 L128. destruct KC as [(_ & _ & X & _)|[(_ & _ & X & _)|(_ & _ & X & _)]];lia. }
 assert (LL:liftP (length (tieL lt qs)) P=dP ff).
 { rewrite tie_len,EP,lift_row,ES. f_equal. clear - Ln. fold M in Ln. lia. }
 rewrite <-(tie_len lt qs) in Sk. rewrite Ew in Sk.
 revert Ref Pall Sk LL Gs Yb Yr Chk Wb Wr Band Suf Pw Len TE.
 unfold Cc. rewrite <-ET. intros.
 eexists (lin3i38_root.bump ws),(tieL lt qs),P,t,R,c1.
 eexists _,_,_,_,_,_.
 split;[exact (progress_trans _ _ _ _ Run1 Run2)|].
 split;[exact Ref|]. split;[exact Pall|]. split;[split;[rewrite TE;reflexivity|exists t,w;exact Rs]|]. split;[exact LL|].
 split;[exact Sk|]. split;[exact Len|]. split;[exact Gs|]. split;[exact Yb|]. split;[exact Yr|].
 split;[exact Chk|]. split;[exact Wb|]. split;[exact Wr|]. split;[exact Band|]. split;[exact Suf|].
 split;[exact NS'|exact Pw].
Qed.
