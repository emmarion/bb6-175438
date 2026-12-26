(* lin3xy2_mid (stage lin3xy2), written by work/lin3xy2/gen_step.py from lin3x11_mid / lin3xg2_call / lin3xg2_midc: the orbit of the line's rows with the word they leave as a MAP B of the free tail (leaning rows are no ledger rows).
   endsCallM, midOrbitM, lineMidM: as endsCall, midOrbitG, lineMidC.  line_midM: the proof of line_midCG.  No level, no step bound. *)
From BusyCoq Require Individual62.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e267_class lin3e288_reserve lin3e34_tr lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3e570_slots lin3e584_row lin3e630_seed lin3e640_stop lin3e739_lower lin3e739_pay lin3e93_sweep lin3ex6_mid lin3ex6_open lin3ex6u_c_h50_bridge lin3ex6u_c_i37_inst lin3ex6u_c_i41_zone lin3ex6u_c_x03_v_i41_tenc lin3f27_fold lin3h17_e512_turn lin3h18_touch lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h48_s7 lin3h51_adm lin3h53_stack lin3h81_after lin3i25_sizes lin3i27_grow lin3i31_tower lin3i34_ten lin3i35_chain lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i41_bridge lin3i41_eleven lin3i41_inst lin3i41_prices lin3i41_tenf lin3i41_zone lin3i42_end lin3v20_mid lin3w09_root lin3x03_mid lin3x11_mid lin3x17_row lin3x21_open lin3x21_size.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e226_space lin3e288_reserve lin3e525_tick lin3h17_e512_turn lin3h18_touch lin3h22_values.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h48_s7 lin3h51_adm lin3h40_route.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation rowP := lin3i25_sizes.rowP.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation profile := lin3e584_row.profile.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation liftP := lin3f27_fold.liftP.
From L3 Require Import lin3v20_mid.
From L3 Require Import lin3x11_mid.
From L3 Require lin3xg2_call.
From L3 Require Import lin3xg2_call.
From L3 Require Import lin3r_rules lin3b2_rle.
From L3 Require lin3h17_e546_gate lin3h05_origin.
Definition endsCallM (n m:nat) (l:list (ldat*Z)) (h:nat) (B:list run->list run) : Prop :=
 forall (FbN:N) (R:list run) (t:list lev) (c:Q*tape), lin3i36_visit.stackV (lin3i36_line.callV n FbN) l R h t c ->
 exists dst, c -[tm]->+ dst /\ lin3w09_root.callEnd n m FbN [] (B (lin3e20_zone.runsZ (lin3i38_kept.topP (Pnx (lin3e223_place.upperP (level n))) l) t R)) dst.
Definition midOrbitM n m j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (B:list run->list run) : Prop :=
 let ka:=level n in let M:=ka-6 in let d2:=lin3e41_fin.d3K ka j j 0 in
 let amK:=@lin3h22_values.amountAt true ka 0 in let C:=Pnx (lin3e223_place.upperP ka) in
 let h:=hc+lin3i37_bridge.tcnt lt qs in
 lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 (dscG ka) 0 (S M)) 10=lc++lt /\
 lin3i36_line.aligned ((d2,amK,13*4^(S M)-3)::lc) hc /\
 lin3i38_kept.topP C ((d2,amK)::lin3i36_line.rowsOf lc)=P /\ P=rowP C (S (length lc)) /\ length lc+length lt=S M /\
 0<lin3i37_bridge.tcnt lt qs /\
 (forall FbN,lin3i36_visit.visitsV P g h (lin3i36_visit.stackV (lin3i36_line.callV n FbN) ((d2,amK)::lin3i36_line.rowsOf lc))) /\
 lin3i37_bridge.tieOK lt qs P g hc /\
 (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q) /\
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) /\
 endsCallM n m ((d2,amK)::lin3i36_line.rowsOf lc) h B.
(* the tied rows above *)
Definition midT (lt:rowsT) (qs:list nat) (tz:list lin3f27_fold.rowD) : Prop := tz=tieC lt qs /\ exists t w,lin3i41_bridge.risenOver lt qs t w.
Definition lineMidM n m j (B:list run->list run) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let ka:=level n in let z:=ka-7 in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in let f:=lin3i25_sizes.farX e C (ka-4) in let M:=ka-6 in
 forall (FbN:N) kd v (c:Q*tape),
  c0 -[tm]->+ c ->
  2*rowP C (S (S M))+9<=2+v+f -> 2+v+f+5<=rowP C (S (S (S M))) ->
  lin3i41_tenf.irrTenF n (lin3e41_fin.d3K ka j j 0) (dscG ka) FbN M kd (2+v+f) c ->
  exists l P0 zn (R:list run) (c1:Q*tape) gs y g u s p,
   c -[tm]->+ c1 /\
   lin3w09_root.callEnd n m FbN [] (B (runsZ P0 zn R)) c1 /\ lin3i42_end.presentAll P0 l zn /\
   RowsP (lin3i42_end.tieRows l zn) /\ liftP (length l) P0=T /\
   skipn (length l) zn=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton Cc u /\ length gs=5 /\
   Forall (lin3h100_zone.between T T) gs /\ lin3h100_zone.between T (2*T+6) y /\
   (lin3e105_skel.rN y=1 \/ lin3e105_skel.rN y=3) /\
   lin3e51_wakef.bchk (2*T+3) g=true /\ lin3h100_zone.between T (Pnx T) (g-lin3e51_wakef.bneed (2*T+3)) /\
   lin3e105_skel.rN (g-lin3e51_wakef.bneed (2*T+3))=3 /\
   lin3e739_pay.looseBand Cc (Z.to_N (u-lin3e227_upper.tollL Cc)) /\
   lin3e626_kind.suffix s p=den R 0inf /\ (forall one,s<>lin3e626_kind.Swept one) /\
   Cc+(2+v+f)<=p<=Cc+(2+v+f)+2.
Theorem line_midM n m j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (B:list run->list run) :
 9<=level n<=level n -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (level n) j -> liftsAt (level n) ->
 midOrbitM n m j lc lt qs hc P g B ->
 lineMidM n m j B (midT lt qs).
Proof.
 intros K J Cert Lf (Sh & Al & EP0 & EP & Ln & Tp & Vis & Tie & Lim & Room & Ends).
 unfold lineMidM.
 intros FbN kd v c Start He1 He2 Ten.
 set (C:=Pnx (lin3e223_place.upperP (level n))) in *. set (M:=level n-6) in *.
 set (T:=dP (profile (level n) (S (level n-7)))) in *. set (Cc:=Pnx T) in *.
 set (d2:=lin3e41_fin.d3K (level n) j j 0) in *.
 set (ff:=dscG (level n) (S (level n-6))) in *.
 destruct (lin3i41_zone.ten_startNF n d2 (dscG (level n)) FbN (level n-6) kd _ c lc lt qs hc P g _ Ten Sh Al (Vis FbN) Tie (le_n _) Tp)
   as (R & v' & w & t & mid & Run1 & St & Far & Rs & AT & VF).
 destruct (Ends FbN R t mid St)
   as (c0' & Run2a & CE).
 rename c0' into c1. pose proof Run2a as Run2. pose proof CE as Ref.
 fold C in Ref. rewrite EP0 in Ref.
 destruct (tie_present lt qs P g hc t w Tie Rs) as (Pall & Sk & TE).
 pose proof (lin3ex6u_c_x03_v_i41_tenc.rects_ten n j j 0 j K J Cert Lf (level n-6) (le_n _)) as Rc.
 fold d2 ff in Rc. unfold lin3i35_chain.UfN,lin3i35_chain.KfN in Rc. rewrite Nat.sub_diag in Rc.
 change (13*4^0-4) with 9 in Rc. change (7*4^0-3) with 4 in Rc.
 pose proof (eq_sym (lin3i27_grow.baseT_low n d2 (dscG (level n)) (S (level n-6)))) as E0.
 revert Rc E0 AT VF.
 generalize (lin3i27_grow.baseT n d2 (dscG (level n)) (S (level n-6))).
 generalize (lin3e570_ready.childClock (lin3i27_grow.lowD d2 (dscG (level n)) (S (level n-6))) (lin3i27_grow.lowR n d2 (dscG (level n)) (S (level n-6)))).
 match goal with |- context[rowRect ff ?W _ _ _] => generalize W end.
 intros W x r Rc E0 AT VF.
 pose proof (proj1 (proj2 Rc)) as RA.
 pose proof (lin3ex6u_c_i41_zone.pair_row ff W x 9 4 Rc (lin3i41_zone.res_row (level n) (level n-6) ltac:(clear - K;lia))
   (lin3i41_zone.mod_row (level n) (S (level n-6))) r w E0 (le_n _) (le_n _) VF) as PR.
 pose proof (lin3i41_eleven.eleven_word ff r v' w RA AT PR) as EW.
 unfold lin3i41_eleven.elevenWord in EW. cbv zeta in EW.
 destruct EW as (Ew & Len & L128 & Gs & Yb & Yr & Chk & Wb & Wr & NS & _).
 assert (FF:lin3e630_seed.fourFund ff r 3).
 { split.
   - intros i Hi. rewrite <-E0. apply (lin3ex6u_c_h50_bridge.rect_fund _ W _ _ _ Rc i);[clear - Hi;lia|].
     pose proof (Nat.Div0.div_le_mono i 6 2 ltac:(clear - Hi;lia)) as Hd. change (6/2) with 3 in Hd. clear - Hd. lia.
   - rewrite <-E0. exact (proj1 (lin3ex6u_c_h50_bridge.rect_hit _ W _ _ _ Rc 1 ltac:(clear;lia) ltac:(clear;lia))). }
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
 eexists (tieL lt qs),P,t,R,c1.
 eexists _,_,_,_,_,_.
 split;[exact (progress_trans _ _ _ _ Run1 Run2)|].
 split;[exact Ref|]. split;[exact Pall|]. split;[split;[rewrite TE;reflexivity|exists t,w;exact Rs]|]. split;[exact LL|].
 split;[exact Sk|]. split;[exact Len|]. split;[exact Gs|]. split;[exact Yb|]. split;[exact Yr|].
 split;[exact Chk|]. split;[exact Wb|]. split;[exact Wr|]. split;[exact Band|]. split;[exact Suf|].
 split;[exact NS'|exact Pw].
Qed.
