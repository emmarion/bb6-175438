(* lin3xs6_z_v11_rear: lin3v11_rear WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v11_rear. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e584_plan lin3e584_row lin3e626_kind lin3e714_train lin3xs6_z_e714_train lin3e727_six lin3xs6_z_e727_six lin3e740_train lin3xs6_z_e740_train lin3e741_train lin3e756_step lin3e769_width lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f29_tail lin3f49_tail lin3i03_meter lin3i08_kind lin3i13_tail lin3i22_rear lin3i44_rear lin3xs6_z_i44_rear lin3i44_tape lin3xs6_z_i44_tape lin3i48_rear lin3v11_enter lin3xs6_z_v11_enter lin3v11_loose lin3xs6_z_v11_loose lin3v11_train lin3xs6_z_v11_train lin3v11_wordall lin3xs6_z_v11_wordall lin3v11_zone lin3xs6_z_v11_zone.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e221_loop lin3e584_plan lin3e584_row lin3e626_kind lin3b2_rle.
Import ListNotations.
From Coq Require Import String.
From L3 Require Import lin3e756_step lin3e769_width lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3v11_rear.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e699_pin.measured lin3e785_join.entryPrices lin3e786_test.secondOK lin3e696_law.rootCase lin3e716_rise.rootRear.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e699_pin.measured lin3e785_join.entryPrices lin3e786_test.secondOK lin3e696_law.rootCase lin3e716_rise.rootRear.
Local Notation nextAt := lin3i22_rear.nextAt.
Lemma kind_nextA (r:Z) M n i early (B:lin3e756_step.sizes) (R:list run) Pc qf b (c:Q*tape) :
 (1<=r<=r)%Z -> lin3i08_kind.endKind n i early B R Pc qf ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i early-7))%Z -> c0 -[L3]->+ c ->
 lin3i03_meter.metAt M (S n) (fun s=>lin3xs6_z_e727_six.funding r false Pc qf b s) (den R) c ->
 exists dst,c -[L3]->+ dst /\ nextAt n i early B dst.
Proof.
 intros Rr (Q & p & Room & [(N & Pay & Fund & Tail & Sw & Bs)|(zz & K & Z1 & Z2 & Alt & Pay & Tail & Sw & Bs)]) Cap Start At.
 - pose proof (lin3xs6_z_i44_rear.met_releaseR r _ M (S n) Pc qf b R c ltac:(lia) Q Cap At) as MR.
   destruct (lin3xs6_z_v11_wordall.word_allG r early (S n) i Pc qf p b R c Rr N Room Pay Fund Start Tail Sw MR)
     as (dst & T & I & Run & AS & Wd).
   exists dst. split;[exact Run|]. left. exists true,(lin3e741_train.bareEnd qf p),T,I. exact (conj Bs (conj AS Wd)).
 - pose proof (lin3xs6_z_i44_rear.met_releaseR r _ M (S n) Pc qf b R c ltac:(lia) Q Cap At) as MR.
   destruct (lin3xs6_z_v11_train.markers_allG r early (S n) zz i Pc qf p b R c Rr K Z1 Z2 Alt Room Pay Start Tail Sw MR)
     as (dst & T & I & Run & AS & Wd).
   exists dst. split;[exact Run|]. left. exists false,(lin3e740_train.endSize qf p),T,I. exact (conj Bs (conj AS Wd)).
Qed.
Lemma rear_kindA (r:Z) n z j i early (B:lin3e756_step.sizes) (t:bool) u r0 (R:list run) Pc qf b M (c:Q*tape) :
 (1<=r<=r)%Z -> level n=z+7 -> 4<=n -> lin3i22_rear.iceExp (S n) j ->
 lin3f29_tail.stableTail t u r0 (level n) z R -> lin3i22_rear.endArithG n z j i early B t u r0 Pc qf ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i early-7))%Z -> c0 -[L3]->+ c ->
 lin3i03_meter.metAt M (S n) (fun s=>lin3xs6_z_e727_six.funding r false Pc qf b s) (den R) c ->
 exists dst,c -[L3]->+ dst /\ nextAt n i early B dst.
Proof.
 intros Rr Ek N2 (J1 & J2 & J3) St EA Cap Start At.
 destruct (lin3i13_tail.tail_pinned t u r0 (level n) z R Ek St) as (rho & Lo & Sz & Sf).
 cbv zeta in Sz,Sf. specialize (EA rho Lo Sz). cbv zeta in EA.
 destruct (lin3e626_kind.nextKind (lin3e626_kind.nextKind (lin3e626_kind.Swept t) r0) rho) eqn:E.
 - exact (kind_nextA r M n i early B R Pc qf b c ltac:(lia) (EA R Sf) Cap Start At).
 - exact (kind_nextA r M n i early B R Pc qf b c ltac:(lia) (EA R Sf) Cap Start At).
 - exact (kind_nextA r M n i early B R Pc qf b c ltac:(lia) (EA R Sf) Cap Start At).
 - destruct EA as (Ee & I0 & I7 & Q16 & Room & Q66 & HP & E1 & E2 & E3 & Al & Aff). subst early.
   change (lin3e769_width.upperLimit (level (S n)) i false) with (lin3e584_plan.altitude (level (S n)) (S i)) in Cap.
   pose proof (lin3xs6_z_i44_rear.met_releaseR r _ M (S n) Pc qf b R c ltac:(lia) Q16 Cap At) as MR.
   destruct (lin3xs6_z_v11_enter.ice_enterG r (S n) Pc qf _ b R c j _ i Rr ltac:(lia) ltac:(unfold level;lia) Start
     Room Q66 Sf MR J1 J2 J3 HP E1 E2 E3 Al I0 I7 Aff (le_n _)) as (gd & src & Run & After & W).
   exists src. split;[exact Run|]. right. do 2 eexists. exact (conj After W).
Qed.
Theorem top_rear_metA (r:Z) M n z w (R:list run) q b (c:Q*tape) :
 let k:=level n in let T:=dP (lin3e584_row.profile k (S z)) in let Cc:=Pnx T in
 7<=k -> z+7<=k -> (1<=r<=r)%Z ->
 lin3f49_tail.tenFull k z 0 w ->
 64<=q -> Z.to_nat (r-536870912)+(T+40)<=q+5 -> q+5+3*T+12<=lin3e714_train.limit T -> lin3xs6_z_v11_loose.looseRoomG (r+2) Cc (q+5+3*T+9) ->
 lin3xs6_z_i44_tape.atGM M (S n) r T (lin3f27_link.F1,b) q (runsZ T w R) c ->
 exists dst bb,c -[L3]->* dst /\
  lin3i03_meter.metAt M (S n) (fun s=>lin3xs6_z_e727_six.funding (r+3) false (PEof Cc) (q+5+3*T+9+Cc+3) bb s) (den R) dst.
Proof.
 intros k T Cc K Z0 Rr Full Q Q2 U Room At.
 destruct (lin3i48_rear.top_fullT k z w K Z0 Full) as (gs & yy & g & uu & Ew & L128 & (Len & _ & Yb & Yr & Chk & Wb & Wr) & Gs & LB).
 fold T in Ew,L128,Yb,Chk,Wb,Wr,Gs,LB. fold Cc in Ew,LB. subst w.
 assert (R0:lin3xs6_z_f10_guard.rOK r) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 assert (R2:lin3xs6_z_f10_guard.rOK (r+2)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 destruct (lin3xs6_z_v11_zone.met_top_rearG M (S n) r T gs yy g uu R c q b R0 R2 L128 Gs Yb (or_introl Yr) Chk Wb Wr Q
   ltac:(rewrite Len;exact Q2) ltac:(rewrite Len;exact U) ltac:(rewrite Len;exact Room) LB At) as (dst & Run & Rear).
 cbv zeta in Rear. rewrite Len in Rear. fold Cc in Rear.
 replace (r+2+1)%Z with (r+3)%Z in Rear by lia.
 exists dst. eexists. exact (conj Run Rear).
Qed.
Theorem top_nextA (r:Z) M n z j i (B:lin3e756_step.sizes) (t:bool) u r0 w (R:list run) q b (c:Q*tape) :
 let k:=level n in let T:=dP (lin3e584_row.profile k (S z)) in let Cc:=Pnx T in
 k=z+7 -> 4<=n -> (1<=r<=r)%Z ->
 lin3f49_tail.tenFull k z 0 w -> lin3f29_tail.stableTail t u r0 k z R ->
 64<=q -> Z.to_nat (r-536870912)+(T+40)<=q+5 -> q+5+3*T+12<=lin3e714_train.limit T -> lin3xs6_z_v11_loose.looseRoomG (r+2) Cc (q+5+3*T+9) ->
 lin3i22_rear.iceExp (S n) j ->
 lin3i22_rear.endArithG n z j i false B t u r0 (PEof Cc) (q+5+3*T+9+Cc+3) ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z -> c0 -[L3]->+ c ->
 lin3xs6_z_i44_tape.atGM M (S n) r T (lin3f27_link.F1,b) q (runsZ T w R) c ->
 exists dst,c -[L3]->+ dst /\ nextAt n i false B dst.
Proof.
 intros k T Cc Ek N4 Rr Full St Q Q2 U Room JE EA Cap Start At.
 destruct (top_rear_metA r M n z w R q b c ltac:(fold k;lia) ltac:(fold k;lia) ltac:(lia) Full Q Q2 U Room At)
   as (mid & bb & Run & Rear).
 destruct (rear_kindA (r+3) n z j i false B t u r0 R _ _ bb M mid ltac:(lia) Ek N4 JE St EA Cap
   (progress_evstep_trans _ _ _ _ Start Run) Rear) as (dst & Run2 & Nx).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Run2)|exact Nx].
Qed.
Theorem top_next_regularA (r:Z) M n z i (B:lin3e756_step.sizes) w (R:list run) q b (c:Q*tape) :
 let k:=level n in let T:=dP (lin3e584_row.profile k (S z)) in let Cc:=Pnx T in
 k=z+7 -> (1<=r<=r)%Z ->
 lin3f49_tail.tenFull k z 0 w ->
 64<=q -> Z.to_nat (r-536870912)+(T+40)<=q+5 -> q+5+3*T+12<=lin3e714_train.limit T -> lin3xs6_z_v11_loose.looseRoomG (r+2) Cc (q+5+3*T+9) ->
 lin3i08_kind.endKind n i false B R (PEof Cc) (q+5+3*T+9+Cc+3) ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z -> c0 -[L3]->+ c ->
 lin3xs6_z_i44_tape.atGM M (S n) r T (lin3f27_link.F1,b) q (runsZ T w R) c ->
 exists dst,c -[L3]->+ dst /\ nextAt n i false B dst.
Proof.
 intros k T Cc Ek Rr Full Q Q2 U Room EK Cap Start At.
 destruct (top_rear_metA r M n z w R q b c ltac:(fold k;lia) ltac:(fold k;lia) ltac:(lia) Full Q Q2 U Room At)
   as (mid & bb & Run & Rear).
 destruct (kind_nextA (r+3) M n i false B R _ _ bb mid ltac:(lia) EK Cap
   (progress_evstep_trans _ _ _ _ Start Run) Rear) as (dst & Run2 & Nx).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Run2)|exact Nx].
Qed.
