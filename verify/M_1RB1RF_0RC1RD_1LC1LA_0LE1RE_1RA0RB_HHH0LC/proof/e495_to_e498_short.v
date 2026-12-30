(* 54 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import lin3e516_digit.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit
 e227_to_e373_lift e237_to_xx0_contact e27_to_e38_up e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor
 e39_to_w48_pow e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e508_to_e510_size e516_to_e581_gate e83_to_e105_model
 e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h15_e504_hist.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e92_inv lin3h05_origin lin3e499_align lin3e504_age lin3e259_trail lin3e257_measured lin3e257_exit
 lin3e523_paid lin3e524_update lin3e530_ledger lin3h15_base.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Definition due ka Q := atDateO irr ka Q.
Definition old ka Q j := aged ka j (due ka (Q-S j)).
Lemma due_step ka Q : (4<=ka)%nat ->
 due ka (S Q)=lam2*due ka Q+kap2K ka.
Proof.
 intro K. unfold due,atDateO. destruct (next_date irr Q) as (_ & I & W).
 rewrite I,W. apply row_value;[exact K|].
 pose proof origin_range. unfold expOK,indexO,countO. fold lineOg. lia.
Qed.
(* The root scans exactly the same ledger as every other row.
   Its initial value is the amount due at date zero. *)
Lemma starting_at ka Q : (4<=ka)%nat ->
 inputAt lam2 (kap2K ka) (due ka 0) Q=due ka Q.
Proof.
 intro K. induction Q as [|Q IH];[reflexivity|].
 rewrite due_step by exact K. rewrite <-IH. reflexivity.
Qed.
Lemma due_mass ka j Q : (4<=ka)%nat ->
 vL lam2 (kap2K ka) (due ka (j+Q))=
 lam2^Z.of_nat j*vL lam2 (kap2K ka) (due ka Q).
Proof.
 intro K. rewrite <-(starting_at ka (j+Q) K),<-(starting_at ka Q K).
 unfold inputAt. rewrite Nat.iter_add. apply scaled_mass.
Qed.
Lemma written_price ka Q : (4<=ka)%nat ->
 trailAt (lowD ka 3) (due ka (S Q))=passAt lam2 (kap2K ka) (due ka 0) Q.
Proof.
 intro K. unfold passAt,trailAt. rewrite starting_at by exact K.
 change (exitR lam2 (kap2K ka) ((due ka (S Q)-kap2K ka)/lam2)=exitR lam2 (kap2K ka) (due ka Q)).
 f_equal. apply exact_quotient;[unfold lam2;lia|]. rewrite due_step by exact K. lia.
Qed.
Theorem written_value ka Q j :
 (4<=ka)%nat -> (j<Q)%nat ->
 trailAt (lowD ka 3) (due ka Q) j=old ka Q j.
Proof.
 destruct Q as [|Q];[lia|]. intros K J. rewrite written_price by exact K.
 pose proof (exit_mass lam2 (kap2K ka) (due ka 0) Q j ltac:(unfold lam2;lia) ltac:(lia)) as E.
 fold (inputAt lam2 (kap2K ka) (due ka 0) (Q-j)) in E.
 rewrite starting_at,<-aged_mass in E by exact K.
 unfold passAt,inputAt,old. change (S Q-S j)%nat with (Q-j)%nat.
 unfold vL,lam2 in E. unfold lam2. lia.
Qed.
End Line.
End lin3h15_e504_hist.

Module lin3h15_e504_class.
Import Znumtheory lin3e504_age lin3e259_trail lin3e257_measured lin3h15_base lin3h15_e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition standard ka x := (x mod lin3e9_inv.mZ (ka+5)=lin3e38_k2.c2K ka)%Z.
Section Line.
Context {LINE_ : Line}.
Local Notation class_date := (@lin3h15_base.class_date LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Definition writes ka Q m := map (trailAt (lowD ka 3) (due ka Q)) (seq 0 m).
Theorem marker_class ka Q j :
 4<=ka -> j<Q -> first_date ka+S j<=Q ->
 standard ka (trailAt (lowD ka 3) (due ka Q) j).
Proof.
 intros K J H. unfold standard. rewrite written_value by assumption.
 unfold old. rewrite aged_class by lia. apply class_date;lia.
Qed.
End Line.
End lin3h15_e504_class.

Module lin3h15_e504_update.
Import lin3e27_geo lin3e38_k2 lin3e259_trail lin3e257_measured lin3e34_tr
 lin3e530_ledger lin3h15_base lin3h15_e504_hist lin3h15_e504_class.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Definition mark ka Q := trailAt (lowD ka 3) (due ka Q).
Lemma root_ledger ka Q m : 4<=ka -> (Q=0 -> m=0) ->
 ledger lam2 (kap2K ka) (due ka 0) Q m=writes ka Q m.
Proof.
 intros K M. destruct Q as [|Q];[rewrite M by reflexivity;reflexivity|].
 unfold ledger,tagged,writes. rewrite written_price by exact K.
 replace (S Q-1) with Q by lia. reflexivity.
Qed.
Theorem rewrite_row ka Q m P : (4<=ka)%nat -> (m<=Q)%nat ->
 newL P (due ka Q) (writes ka Q m)=writes ka (S Q) (S m).
Proof.
 intros K M. rewrite <-!root_ledger by lia. rewrite <-(starting_at ka Q K).
 apply rewrite_ledger;[unfold lam2|];lia.
Qed.
Theorem drop_row ka Q m P : (4<=ka)%nat -> (m<=Q)%nat ->
 removelast (newL P (due ka Q) (writes ka Q m))=writes ka (S Q) m.
Proof.
 intros K M. rewrite rewrite_row by assumption. unfold writes.
 rewrite seq_S,map_app. apply removelast_last.
Qed.
End Line.
End lin3h15_e504_update.

Module lin3h15_e504_band.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e92_inv lin3e227_relay lin3h05_origin lin3e504_age lin3e498_band lin3h15_base lin3h15_e504_hist.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K.
Lemma band_max ka r : lin3e498_band.highBand ka r -> r<=lin3e38_fin.M2K ka.
Proof.
 intros (_ & [_ H] & _). unfold lin3e38_fin.M2K. apply Z.div_le_lower_bound;[lia|].
 unfold lin3e38_fin.D02K,lin3e223_place.upperP in H. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Lemma due_band ka Q :
 (4<=ka)%nat -> (40+8*Q<=12*ka)%nat -> highBand ka (due ka Q).
Proof.
 intros K H. pose proof origin_range. unfold due,atDateO,balanceAt,indexO,countO. fold lineOg.
 apply early_band;[exact K|unfold expOK;lia|lia].
Qed.
End Line.
End lin3h15_e504_band.

Module lin3e504_band.
Local Open Scope nat_scope.
Notation due_band := (@lin3h15_e504_band.due_band false).
Notation band_max := lin3h15_e504_band.band_max.
End lin3e504_band.

Module lin3h15_e505_pay.
Import lin3e27_geo lin3e34_tr lin3e223_place lin3e38_k2 lin3e257_exit lin3e257_gate lin3e257_measured lin3e259_trail lin3h15_base lin3h15_e504_hist
 lin3h15_e504_class lin3h15_e504_update.
Local Open Scope Z_scope.
Local Opaque kap2K.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Definition exitPay ka Q m := outR (lowD ka 3) (due ka Q) m.
Theorem mark_out ka Q j : (4<=ka)%nat ->
 mark ka (S Q) j=exitPay ka Q j.
Proof.
 intro K. unfold mark. rewrite written_price by exact K.
 unfold lin3e530_ledger.passAt. rewrite starting_at by exact K. reflexivity.
Qed.
Lemma last_out ka Q m : (4<=ka)%nat -> (m<=Q)%nat ->
 last (newL (upperP ka) (due ka Q) (writes ka Q m)) 0=exitPay ka Q m.
Proof.
 intros K M. rewrite rewrite_row by assumption.
 unfold writes. rewrite seq_S,map_app. cbn [map]. rewrite last_last. exact (mark_out ka Q m K).
Qed.
End Line.
End lin3h15_e505_pay.

Module lin3h15_e505_step.
Import lin3e34_tr lin3e223_place lin3e38_fin lin3e257_budget lin3e257_measured lin3h15_base lin3h15_e504_hist lin3h15_e504_class.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Definition frame ka Q (v:fields) : lst :=
 let '(m,G,a,b):=v in (writes ka Q m,G,a,b).
Definition line ka Q v z := lvOf (upperP ka) (frame ka Q v)::z.
Definition fundsAt ka Q v := lin3e34_tr.GI (upperP ka) (M2K ka) (frame ka Q v).
Definition advance ka Q v := localNext (lowD ka 3) (due ka Q) v.
End Line.
End lin3h15_e505_step.

Module lin3e504_hist.
Local Open Scope nat_scope.
Notation due := (@lin3h15_e504_hist.due false).
Notation old := (@lin3h15_e504_hist.old false).
Notation due_step := (@lin3h15_e504_hist.due_step false).
Notation due_mass := (@lin3h15_e504_hist.due_mass false).
Notation written_value := (@lin3h15_e504_hist.written_value false).
End lin3e504_hist.

Module lin3e504_class.
Import Znumtheory lin3e502_date lin3e259_trail lin3e257_measured lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Notation writes := (@lin3h15_e504_class.writes false).
Notation standard := lin3h15_e504_class.standard.
End lin3e504_class.

Module lin3e505_step.
Local Open Scope Z_scope.
Notation line := (@lin3h15_e505_step.line false).
Notation fundsAt := (@lin3h15_e505_step.fundsAt false).
Notation advance := (@lin3h15_e505_step.advance false).
End lin3e505_step.

Module lin3h15_e505_clock.
Import lin3e257_measured lin3e257_forget lin3e259_index lin3h15_base lin3h15_e504_hist lin3h15_e505_step.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ordinary Q v := lin3e257_forget.phaseR v=lin3e259_index.clockAt Q /\ lin3e257_forget.markers v=lin3e259_index.markerAt 2 Q.
Lemma old_enough Q v : ordinary Q v -> lin3e257_forget.markers v<=Q.
Proof.
 intros [_ E]. rewrite E. unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (Q+1) 2). lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Lemma next_ordinary ka Q v : ordinary Q v -> ordinary (S Q) (advance ka Q v).
Proof.
 intros [A B]. pose proof (markers_at (lowD ka 3) (due ka Q) v 1) as L.
 pose proof (phase_at (lowD ka 3) (due ka Q) v 1) as F.
 rewrite A,B,marker_add,Nat.add_1_r in L. rewrite A in F.
 unfold clockAt in F. rewrite Nat.add_mod_idemp_l,Nat.add_1_r in F by lia.
 exact (conj F L).
Qed.
End Line.
End lin3h15_e505_clock.

Module lin3e505_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary false).
Notation old_enough := lin3h15_e505_clock.old_enough.
Notation ordinary := lin3h15_e505_clock.ordinary.
End lin3e505_clock.

Module lin3e503_high.
Import lin3e223_place Znumtheory Zpow_facts lin3e38_fin lin3e503_direct.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition exact_high ka d :=
 lin3e15_ucls.LandG lin3e15_inst.ucfz (upperP ka) (Z.to_N d) /\ merge_test (upperP ka) (D02K ka) d.
End lin3e503_high.

Module lin3e503_class.
Import lin3e9_inv lin3e223_place lin3e38_k2 Znumtheory Zpow_facts lin3e38_fin lin3e498_band lin3e498_cross lin3e503_high lin3e522_pattern.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem cert_full ka d h k c :
 (3<=ka)%nat -> highBand ka d -> d mod mZ h=c ->
 highWindow ka h k c -> exact_high ka d.
Proof.
 intros K (B & Band & _) C (Wo & Win).
 set (P:=upperP ka).
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[(clear;lia)|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 exact (class_tests P d
        (lv2_window ka h k c K Wo Win) V C).
Qed.
Theorem class_full ka d :
 (3<=ka)%nat -> highBand ka d -> d mod mZ (ka+5)=c2K ka -> exact_high ka d.
Proof.
 intros K B C. exact (cert_full ka d (ka+5) (ka+5) (c2K ka) K B C (lin3e38_win.paired2 ka K)).
Qed.
Local Open Scope nat_scope.
End lin3e503_class.

Module lin3h15_e505_survive.
Import lin3e504_age lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Definition atAge ka Q d := aged ka (Q-d) (due ka d).
Lemma written_exit ka Q j : 4<=ka -> j<=Q ->
 exitPay ka Q j=atAge ka Q (Q-j).
Proof.
 intros K J. rewrite <-mark_out by exact K. unfold mark. rewrite written_value by lia.
 unfold old,atAge. replace (Q-(Q-j)) with j by lia.
 replace (S Q-S j) with (Q-j) by lia. reflexivity.
Qed.
End Line.
End lin3h15_e505_survive.

Module lin3e495_res.
Import lin3e83_law lin3e92_inv lin3e92_crossz lin3e224_class lin3e35_kap lin3e38_k2
 lin3e93_sweep lin3e508_size lin3e9_inv lin3e27_geo lin3e302_slope lin3e302_positive lin3e309_factors.
Local Open Scope Z_scope.
(* Both brackets in pairGain reduce to -1. The token contributes
   -17 and the remaining product gives 1021*267911425 = 273537564925. *)
Lemma upper_mass ka i t m h :
 (3<=ka)%nat -> (2*S h<=P0K ka)%nat -> (i=m+2*(2+t))%nat ->
 (mZ h | 15*vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))+
    (lam2-1)*((87+30*p4 ka)*(273537564925*factorY m (2+t)))).
Proof.
 intros K W E. rewrite factor_balance,(vv_tok ka K) by (unfold expOK;lia).
 replace (15*(magnify ka*(17*Yq ka i (2+t)*(5*Bq ka-1)))+
          (lam2-1)*((87+30*p4 ka)*(273537564925*factorY m (2+t)))) with
   ((15*priceGain ka+(lam2-1)*273537564925)*Yq ka i (2+t)) by
   (unfold priceGain;rewrite (splitY ka i m (2+t) ltac:(lia) E);ring).
 apply Z.divide_mul_l. rewrite price_factor,base_four by exact K.
 set (x:=base_power ka). apply (Z.divide_trans _ x);[apply mZ_div2;unfold pK;lia|].
 destruct (pair_mod 256 (16*x^4)) as [z Z0]. rewrite Z0.
 exists (255*1021*267911425*(16*z*x^3*((20*x+1)*(480*x^2-1))+
     267911425*(480*x*(20*x+1)-20))).
 unfold lam2,spread,muL. ring.
Qed.
End lin3e495_res.

Module lin3h16_e507_seq.
Import lin3e9_unit lin3e9_inv lin3e27_merge lin3e223_place lin3e227_upper lin3e257_budget lin3e38_sz lin3h15_base lin3h15_e505_pay lin3h15_e505_step.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Definition fee ka d :=
 let P:=upperP ka in let b:=exitPay ka (2*d+1) (S d) in let c:=exitPay ka (2*d+2) (S d) in
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.to_N (gz G+4*c-KR P-tollL P).
Definition phaseThree ka d G g :=
 advance ka (2*d+2) (advance ka (2*d+1) (S d,G,Some g,None)).
Theorem phase_fee ka d G g :
 exists f, phaseThree ka d G g=((S (S d)),(6*lin3e0_fastphi.LpF (upperP ka))%N,
    Some (fee ka d),Some f).
Proof.
 unfold phaseThree,advance. cbn [localNext]. eexists. reflexivity.
Qed.
End Line.
End lin3h16_e507_seq.

Module lin3h16_e512_turn.
Import lin3e223_place lin3h15_base lin3h15_e505_step lin3h16_e507_seq.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque fee.
Definition startRow d G : lin3e257_budget.fields := (d,G,None,None).
Section Line.
Context {LINE_ : Line}.
Local Notation phase_fee := (@lin3h16_e507_seq.phase_fee LINE_).
Definition lastRow ka d G :=
 advance ka (2*d+2) (advance ka (2*d+1) (advance ka (2*d) (startRow d G))).
Definition far ka d G :=
 match snd (lastRow ka d G) with Some f=>f | None=>0%N end.
Lemma last_shape ka d G :
 lastRow ka d G=(S (S d),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka d),Some (far ka d G)).
Proof.
 assert (B:exists g, advance ka (2*d) (startRow d G)=
    (S d,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some g,None)) by (eexists;reflexivity).
 destruct B as [g E]. unfold far,lastRow. rewrite E.
 destruct (phase_fee ka d (6*lin3e0_fastphi.LpF (upperP ka))%N g) as [f F].
 unfold phaseThree in F. rewrite F. reflexivity.
Qed.
End Line.
End lin3h16_e512_turn.

Module lin3h16_e511_rem.
Import lin3e35_kap lin3e27_geo lin3e38_k2 lin3e9_inv lin3e508_dist lin3e508_size lin3e495_res lin3e227_relay lin3h05_origin lin3e504_age lin3e93_sweep
 lin3h15_base lin3h15_e504_hist lin3h16_e511_scale.
Local Open Scope Z_scope.
Local Opaque kap2K.
Definition fixedFee ka := 5960*lin3e93_sweep.p4 ka+115.
(* The same centered mass test gives the root fee directly:
   15*c2z = -fixedFee. *)
Lemma price_mass ka h x y : (3<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 ((mZ h | 15*vL lam2 (kap2K ka) x+(lam2-1)*y) <->
  exists z,15*x= -fixedFee ka-y+p4 (S h)*z).
Proof.
 intros K H. pose proof (centered ka 0 h 15 x y K ltac:(unfold PbK;lia)) as C.
 change ((mZ h | 15*vL lam2 (kap2K ka) x+(lam2-1)*y) <-> (mZ h | 15*(x-c2z ka)+y)) in C.
 rewrite C,mZ_p4. pose proof (lin3e38_win.c2z3 ka K) as E. rewrite <-p4_eq in E.
 unfold fixedFee. split;intros [z Z0];exists z;lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Definition comp ka d j := (87+30*p4 ka)*weight d j.
Theorem paid_mass ka d j h :
 (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 (mZ h | 15*vL lam2 (kap2K ka) (aged ka j (due ka d))+(lam2-1)*comp ka d j).
Proof.
 intros K B. rewrite aged_mass.
 replace (15*(muL lam2^Z.of_nat j*vL lam2 (kap2K ka) (due ka d))+(lam2-1)*comp ka d j)
   with (muL lam2^Z.of_nat j*(15*vL lam2 (kap2K ka) (due ka d)+(lam2-1)*comp ka d 0))
   by (unfold comp,weight;change (muL lam2^Z.of_nat 0) with 1;ring).
 apply Z.divide_mul_r. pose proof origin_range as O.
 unfold due,atDateO,balanceAt,indexO,countO,comp,weight. fold lineOg.
 change (muL lam2^Z.of_nat 0) with 1. rewrite Z.mul_1_r.
 replace (5-lineOg+2*d)%nat with (2+(3-lineOg+2*d))%nat by lia.
 apply upper_mass;lia.
Qed.
Theorem paid_low ka d j h :
 (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 exists z,15*aged ka j (due ka d)= -fixedFee ka-comp ka d j+p4 (S h)*z.
Proof.
 intros K B. apply (proj1 (price_mass ka h _ _ ltac:(lia) B)).
 exact (paid_mass ka d j h K B).
Qed.
End Line.
End lin3h16_e511_rem.

Module lin3e511_rem.
Local Open Scope nat_scope.
Notation comp := (@lin3h16_e511_rem.comp false).
Notation paid_low := (@lin3h16_e511_rem.paid_low false).
Notation fixedFee := lin3h16_e511_rem.fixedFee.
End lin3e511_rem.

Module lin3x03_pay.
Import lin3e510_spans lin3e35_kap lin3e508_dist lin3e510_size lin3e511_top lin3e83_law lin3e92_crossz lin3e504_age lin3e9_inv lin3e20_zone lin3e223_place
 lin3e511_rem lin3e35_hcr lin3e498_cross lin3e93_sweep lin3e503_class
 lin3e503_high lin3h15_base lin3h15_e504_hist lin3e498_band lin3h16_e511_scale lin3h16_e511_rem.
Local Open Scope Z_scope.
Lemma upper_level ka : (3<=ka)%nat -> 3*Z.of_nat (lin3e223_place.upperP ka)=184*lin3e93_sweep.p4 ka-40.
Proof.
 intro K. pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)). rewrite <-lin3e93_sweep.p4_eq in H.
 unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e35_kap.P0K. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
(* A retained marker of age j was written at date d and j <= d+1.
   Its current band pays for both tests. Use the large window exactly
   while the standard residue is unavailable. *)
Theorem paid_age ka d j : (4<=ka)%nat -> (j<=S d)%nat ->
 highBand ka (aged ka j (due ka d)) -> exact_high ka (aged ka j (due ka d)).
Proof.
 intros K J B. pose proof origin_range as O.
 destruct (le_dec (spanT d) ka) as [D|D].
 - refine (cert_full ka _ _ _ _ ltac:(lia) B eq_refl _).
   exact (lin3e38_win.upper_window ka ltac:(lia) (spanT d) (widthR (spanT d)) (weight d j) (aged ka j (due ka d))
     ltac:(unfold spanT,widthR in *;lia)
     (wide_credit (spanT d) (widthR (spanT d)) ltac:(unfold spanT,widthR;lia)) (weight_size d j J)
     (fun H=>paid_low ka d j _ K H)).
 - apply class_full;[lia|exact B|]. rewrite aged_class by lia. unfold due.
   apply class_date;[exact K|]. apply (proj2 (correct_date ka d)).
   unfold spanT in D. lia.
Qed.
End Line.
End lin3x03_pay.

Module lin3e511_price.
Local Open Scope nat_scope.
Notation upper_level := lin3x03_pay.upper_level.
End lin3e511_price.

Module lin3h16_e512_hit.
Import lin3e35_kap lin3e27_geo lin3e510_size lin3e223_place lin3e229_hit lin3e504_age lin3h15_base
 lin3h15_e504_hist lin3h16_e511_scale lin3h16_e511_rem.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Definition realHit ka d u :=
 hitY (upperP ka) (aged ka (S d) (due ka d)) (aged ka (S d) (due ka (S d))) u.
Definition payWidth ka d :=
 (ka+lin3e510_spans.contactWidth ka (spanT d) 7 (widthR (spanT (S d)))-1)%nat.
End Line.
End lin3h16_e512_hit.

Module lin3h16_e512_range.
Import lin3e27_geo lin3e38_k2 lin3e504_age lin3h15_base lin3h15_e505_pay.
Local Open Scope Z_scope.
Local Opaque kap2K.
Section Line.
Context {LINE_ : Line}.
Definition payout ka d := exitPay ka (2*d+3) (S (S d)).
Local Opaque aged.
End Line.
End lin3h16_e512_range.

Module lin3h17_e512_turn.
Import lin3e223_place lin3e257_div lin3h16_e512_turn lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e507_seq lin3h16_e512_range.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque token fee.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Definition refund ka d := (Z.to_N (token (upperP ka) (payout ka d) (fee ka d))-2)%N.
End Line.
End lin3h17_e512_turn.

Module lin3e512_turn.
Local Open Scope nat_scope.
Notation refund := (@lin3h17_e512_turn.refund false).
Notation lastRow := (@lin3h16_e512_turn.lastRow false).
Notation last_shape := (@lin3h16_e512_turn.last_shape false).
Notation startRow := lin3h16_e512_turn.startRow.
Definition refreshed m v := lin3h16_e512_turn.startRow m (N.of_nat (v-2)).
End lin3e512_turn.

Module lin3h15_e525_plan.
Import lin3e227_relay lin3h15_base lin3h15_e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt.
Section Line.
Context {LINE_ : Line}.
Lemma amount_at ka Q :
 due ka Q=balanceAt ka (20-3*lineOg+8*Q) (3-lineOg+2*Q).
Proof. reflexivity. Qed.
End Line.
End lin3h15_e525_plan.

Module lin3e505_pay.
Local Open Scope nat_scope.
Notation exitPay := (@lin3h15_e505_pay.exitPay false).
Notation mark_out := (@lin3h15_e505_pay.mark_out false).
Notation last_out := (@lin3h15_e505_pay.last_out false).
End lin3e505_pay.

Module lin3e504_update.
Local Open Scope nat_scope.
Notation mark := (@lin3h15_e504_update.mark false).
Notation rewrite_row := (@lin3h15_e504_update.rewrite_row false).
Notation drop_row := (@lin3h15_e504_update.drop_row false).
End lin3e504_update.

Module lin3e555_order.
Import lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition gainAt l u j := muL l^Z.of_nat j*l^Z.of_nat (u-j).
(* Replacing a plain factor by a marked one never decreases the
   gain. Natural subtraction also covers the truncated initial dates. *)
Lemma gain_order l u j v k :
 2<=l -> (u<=v)%nat -> (j<=k)%nat -> gainAt l u j<=gainAt l v k.
Proof.
 intros L U I. unfold gainAt.
 transitivity (muL l^Z.of_nat j*l^(Z.of_nat (k-j)+Z.of_nat (v-k))).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_r;lia.
 - replace (Z.of_nat k) with (Z.of_nat j+Z.of_nat (k-j)) by lia.
   rewrite !Z.pow_add_r by lia. rewrite Z.mul_assoc.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_l. unfold muL. lia.
Qed.
End lin3e555_order.

Module lin3h17_e546_order.
Import lin3e27_geo lin3e38_k2 lin3e504_age lin3h15_base lin3h15_e504_hist lin3h15_e504_band lin3e555_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Lemma old_mass ka Q j : (4<=ka)%nat ->
 vL lam2 (kap2K ka) (old ka Q j)=gainAt lam2 (Q-1) j*vL lam2 (kap2K ka) (due ka 0).
Proof.
 intro K. unfold old,gainAt. rewrite aged_mass.
 pose proof (@due_mass LINE_ ka (Q-S j) 0 K) as V. rewrite Nat.add_0_r in V.
 replace (Q-1-j)%nat with (Q-S j)%nat by lia. rewrite V. ring.
Qed.
Lemma old_order ka Q j R m : (4<=ka)%nat -> (Q<=R)%nat -> (j<=m)%nat ->
 old ka Q j<=old ka R m.
Proof.
 intros K H J. destruct (@due_band LINE_ ka 0 K ltac:(lia)) as (_ & _ & B).
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B
   (gain_order lam2 (Q-1) j (R-1) m ltac:(unfold lam2;lia) ltac:(lia) J)) as E.
 rewrite <-!old_mass in E by exact K. unfold vL,lam2 in E. lia.
Qed.
Lemma older_floor ka Q j : (4<=ka)%nat ->
 due ka 0<=old ka Q j /\ 0<=vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intro K. pose proof (old_order ka 0 0 Q j K ltac:(lia) ltac:(lia)) as L.
 change (due ka 0<=old ka Q j) in L. destruct (@due_band LINE_ ka 0 K ltac:(lia)) as (_ & _ & B).
 unfold vL,lam2 in *. lia.
Qed.
End Line.
End lin3h17_e546_order.

Module lin3h17_e546_band.
Import lin3e34_tr lin3e223_place lin3e38_fin lin3e257_measured lin3e27_geo lin3e38_k2 lin3e498_band lin3e259_trail lin3h15_base lin3h15_e504_hist
 lin3h15_e504_class lin3h15_e504_band lin3h17_e546_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Local Notation due_band := (@lin3h15_e504_band.due_band LINE_).
Local Notation older_floor := (@lin3h17_e546_order.older_floor LINE_).
Local Notation old_order := (@lin3h17_e546_order.old_order LINE_).
Definition fitsLast ka Q m := old ka (S Q) m<=M2K ka.
Lemma basic_band ka Q j :
 (4<=ka)%nat -> old ka Q j<=M2K ka -> highBand ka (old ka Q j).
Proof.
 intros K B. destruct (older_floor ka Q j K) as [L V].
 destruct (due_band ka 0 K ltac:(lia)) as (R & [T _] & _).
 unfold highBand. split;[lia|]. split;[|exact V].
 unfold M2K in B. unfold D02K,upperP in *. lia.
Qed.
Lemma past_band ka Q m :
 (4<=ka)%nat -> (m<=Q)%nat -> fitsLast ka Q m ->
 Forall (highBand ka) (writes ka Q m).
Proof.
 intros K M X. unfold writes. rewrite Forall_map,Forall_forall.
 intros j J. apply in_seq in J. rewrite written_value by lia. apply basic_band;[exact K|].
 eapply Z.le_trans;[exact (old_order ka Q j (S Q) m K ltac:(lia) ltac:(lia))|exact X].
Qed.
Lemma current_band ka Q m j :
 (4<=ka)%nat -> (m<=Q)%nat -> fitsLast ka Q m -> (j<=m)%nat ->
 highBand ka (trailAt (lowD ka 3) (due ka (S Q)) j).
Proof.
 intros K M X J. rewrite written_value by lia. apply basic_band;[exact K|].
 eapply Z.le_trans;[exact (old_order ka (S Q) j (S Q) m K ltac:(lia) J)|exact X].
Qed.
End Line.
End lin3h17_e546_band.

Module lin3e546_band.
Local Open Scope nat_scope.
Notation fitsLast := (@lin3h17_e546_band.fitsLast false).
End lin3e546_band.

Module lin3x03_u_e546_all.
Import lin3e223_place lin3e503_direct lin3e38_fin lin3e505_clock lin3e259_index
 lin3e498_band lin3e503_high lin3h15_base lin3h15_e504_hist lin3h15_e504_class
 lin3h15_e504_update lin3h15_e505_pay lin3h15_e504_band lin3h17_e546_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Theorem all_dates ka Q m G a b :
 4<=ka -> fitsLast ka Q m -> ordinary Q (m,G,a,b) ->
 lin3e525_pass.tested lin3e15_inst.ucfz (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m) /\
 match a with
 | Some _=>merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 | None=>True end.
Proof.
 intros K H O. pose proof (old_enough _ _ O) as M. change (m<=Q) in M.
 assert (J:2*m<=Q+1).
 { pose proof (proj2 O) as E. change (m=markerAt 2 Q) in E.
   unfold markerAt in E. pose proof (Nat.Div0.mul_div_le (Q+1) 2). lia. }
 assert (Paid:forall j,j<=m -> highBand ka (mark ka (S Q) j) /\ exact_high ka (mark ka (S Q) j)).
 { intros j I. pose proof (@current_band LINE_ ka Q m j K M H I) as B.
   split;[exact B|]. unfold mark. rewrite !written_value in B |- * by lia.
   exact (@lin3x03_pay.paid_age LINE_ ka (S Q-S j) j K ltac:(lia) B). }
 split.
 - split.
   + eapply Forall_impl;[|exact (@past_band LINE_ ka Q m K M H)].
     intros r B. exact (conj (proj1 B) (band_max _ _ B)).
   + rewrite rewrite_row by assumption. unfold writes. rewrite Forall_map,Forall_forall.
     intros j I. apply in_seq in I. destruct (Paid j ltac:(lia)) as (B & A & _).
     exact (conj (conj (proj1 B) (band_max _ _ B)) A).
 - destruct a;[|exact I]. rewrite <-mark_out by exact K. exact (proj2 (proj2 (Paid m (le_n _)))).
Qed.
End Line.
End lin3x03_u_e546_all.

Module lin3h17_e546_gate.
Import lin3e38_fin lin3e259_index lin3e27_geo lin3e38_k2 lin3e504_age
 lin3h15_base lin3h15_e504_hist lin3h17_e546_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kap2K due.
(* Of Q factors, marker m uses m marked factors and Q-m plain ones.
   This is the same account for either initial root value. *)
Definition increase Q :=
 let m:=markerAt 2 Q in (muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m))%Z.
Definition startMassL (b:Line) ka := vL lam2 (kap2K ka) (@due b ka 0).
Definition limitMass ka := vL lam2 (kap2K ka) (M2K ka).
Section Line.
Context {LINE_ : Line}.
Definition rootLimit ka Q := (increase Q*startMassL LINE_ ka<=limitMass ka)%Z.
Theorem limit_iff ka Q : 4<=ka ->
 (rootLimit ka Q <-> fitsLast ka Q (markerAt 2 Q)).
Proof.
 intro K. unfold rootLimit,increase,startMassL,limitMass,fitsLast,old. cbv zeta.
 set (m:=markerAt 2 Q). pose proof (@due_mass LINE_ ka (Q-m) 0 K) as V.
 rewrite Nat.add_0_r in V. rewrite <-Z.mul_assoc,<-V,<-aged_mass.
 change (S Q-S m) with (Q-m). unfold vL,lam2. lia.
Qed.
End Line.
End lin3h17_e546_gate.

Module lin3e507_seq.
Local Open Scope nat_scope.
Notation fee := (@lin3h16_e507_seq.fee false).
End lin3e507_seq.

Module lin3e512_range.
Local Open Scope nat_scope.
Notation payout := (@lin3h16_e512_range.payout false).
End lin3e512_range.

Module lin3h16_e513_gap.
Import lin3e223_place lin3e257_budget lin3e230_cost lin3e512_turn lin3e230_tight lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e512_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque thirdGap.
Section Line.
Context {LINE_ : Line}.
Definition lock ka d j := far ka d (N.of_nat (j-2)).
Definition saved ka d j := thirdGap (upperP ka) (lock ka d j).
Lemma lock_value ka d j :
 lock ka d j=frozen (upperP ka) j (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)).
Proof.
 cbv beta iota zeta delta [lock far lastRow advance startRow localNext snd frozen exitPay].
 reflexivity.
Qed.
End Line.
End lin3h16_e513_gap.

Module lin3h17_e513_gap.
Import lin3e223_place lin3e257_div lin3h15_base lin3h16_e507_seq lin3h16_e512_range lin3h16_e513_gap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque bill payout fee.
Section Line.
Context {LINE_ : Line}.
Definition cost ka d := bill (upperP ka) (payout ka d) (fee ka d)/15.
Definition rest ka d j := saved ka d j-cost ka d.
End Line.
End lin3h17_e513_gap.

Module lin3e513_gap.
Local Open Scope nat_scope.
Notation cost := (@lin3h17_e513_gap.cost false).
Notation rest := (@lin3h17_e513_gap.rest false).
Notation saved := (@lin3h16_e513_gap.saved false).
Notation lock_value := (@lin3h16_e513_gap.lock_value false).
End lin3e513_gap.

Module lin3h17_e514_place.
Import lin3e20_zone lin3e223_place lin3e299_loose lin3h15_base lin3h17_e513_gap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Opaque upperP.
Definition placed ka d v := loose (Pnx (upperP ka)) (rest ka d v).
End Line.
End lin3h17_e514_place.

Module lin3e514_place.
Local Open Scope nat_scope.
Notation placed := (@lin3h17_e514_place.placed false).
End lin3e514_place.

Module lin3h17_e515_fund.
Import lin3e223_place lin3e257_budget lin3e512_turn lin3e288_reserve lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e512_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque upperP.
Section Line.
Context {LINE_ : Line}.
Lemma far_save ka d G :
 far ka d G=save (upperP ka) G (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)).
Proof.
 cbv beta iota zeta delta [far lastRow advance startRow localNext snd save hold exitPay].
 reflexivity.
Qed.
End Line.
End lin3h17_e515_fund.

Module lin3e515_fund.
Local Open Scope nat_scope.
Notation far_save := (@lin3h17_e515_fund.far_save false).
End lin3e515_fund.

Module lin3h17_e516_origin.
Import lin3e504_age lin3h15_base lin3h15_e504_hist lin3h15_e505_pay lin3h15_e505_survive.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque aged due.
Section Line.
Context {LINE_ : Line}.
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Lemma rise_mark ka d j : (4<=ka)%nat ->
 exitPay ka (j+d) j=aged ka j (due ka d).
Proof.
 intro K. rewrite written_exit by lia. unfold atAge.
 replace (j+d-j)%nat with d by lia. replace (j+d-d)%nat with j by lia. reflexivity.
Qed.
End Line.
End lin3h17_e516_origin.

Module lin3e516_price.
Import lin3e9_unit lin3e9_inv lin3e34_tr lin3e227_upper lin3e230_cost lin3e42_fast lin3e508_dist lin3e297_threshold lin3e288_reserve.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR.
Lemma save_exact P G a b :
 RegA P -> rich P G -> 0<=a -> b<=11*4^Z.of_nat P ->
 Z.of_N (save P G a b)=Z.of_N G-8+4*a-KR P-tollL P-MRof P b.
Proof.
 intros R H A U. pose proof (lin3e227_room.merge_cap P b R U) as M.
 unfold B0of in M. fold (tollL P) in M. unfold rich in H.
 pose proof (quad_pos P). rewrite save_form. unfold hold,gz. rewrite !Z2N.id by lia. lia.
Qed.
End lin3e516_price.

Module lin3e549_fee.
Import lin3e39_link lin3e41_tow lin3e237_value lin3e229_hit lin3e230_cost lin3e257_div lin3e271_full lin3e288_reserve lin3e42_fast lin3e34_tr
 lin3e516_price lin3e525_tick lin3e259_origin lin3e288_class.
Local Open Scope Z_scope.
Definition trainAt d x :=
 train_cost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Definition fromRow d x :=
 token (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x).
Definition toRow d x G :=
 further (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x)
   (save (dP d) G (reG (dlam d) (dkap d) x) (rbG (dlam d) (dkap d) x)).
Definition payable4 d x :=
 let l:=dlam d in let k:=dkap d in
 0<=reG l k x /\ 0<=rbG l k x<=dM d /\ 0<=rcG l k x /\ 0<=rdG l k x.
Local Opaque token thirdGap bill.
Lemma train_eq d x :
 LvD d -> payable4 d x ->
 Z.of_N (trainAt d x)=hitCost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Proof. intros D (_ & [B _] & C & _). exact (train_price d _ _ D B C). Qed.
Lemma fromRow_exact d x :
 LvD d -> payable4 d x -> 15*(fromRow d x-6)=income d x.
Proof.
 intros D H. unfold fromRow. rewrite (proj1 (exact_fees _ _ _)).
 unfold yield3,price3. rewrite train_eq by assumption.
 unfold income,EXG,Psi15G,g3G,hitCost. cbv zeta. ring.
Qed.
Local Transparent thirdGap bill.
Lemma toRow_exact d x G :
 LvD d -> RegA (dP d) -> payable4 d x -> rich (dP d) G ->
 15*toRow d x G=15*Z.of_N G+linkPhi d x.
Proof.
 intros D R H T. pose proof H as (A & [B U] & C & X).
 pose proof (max_width d D) as M.
 pose proof (proj2 (exact_fees (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x))) as F.
 unfold toRow,further,thirdGap.
 rewrite save_exact by (try assumption;lia).
 rewrite Z.mul_sub_distr_l,F. unfold bill,price3. rewrite train_eq by assumption.
 unfold linkPhi,phiG,gfG,EBG,Psi15G,g3G,hitCost,MRof,pc3. cbv zeta. ring.
Qed.
End lin3e549_fee.

Module lin3h17_e546_cut.
Import lin3e259_index lin3h15_base lin3h17_e546_order lin3h17_e546_gate.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation old_order := (@lin3h17_e546_order.old_order LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Theorem prior_limit ka Q R :
 4<=ka -> Q<=R -> rootLimit ka R -> rootLimit ka Q.
Proof.
 intros K H. rewrite !limit_iff by exact K. unfold lin3h17_e546_band.fitsLast.
 intro B. eapply Z.le_trans;[|exact B]. apply old_order;[exact K|lia|].
 unfold markerAt. apply Nat.div_le_mono;lia.
Qed.
End Line.
End lin3h17_e546_cut.

Module lin3h17_e549_bounds.
Import lin3e530_ledger lin3e27_geo lin3e38_k2 lin3e259_index lin3e38_fin lin3e504_band lin3h15_base lin3h15_e504_hist lin3h15_e504_update
 lin3h15_e505_pay lin3h17_e546_band lin3h17_e546_gate lin3h17_e546_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation current_band := (@lin3h17_e546_band.current_band LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma dated_bounds ka Q R m :
 4<=ka -> Q<=R -> rootLimit ka R -> m=markerAt 2 Q ->
 (0<=passAt lam2 (kap2K ka) (due ka 0) Q m<=M2K ka)%Z.
Proof.
 intros K H L ->. pose proof (proj1 (limit_iff _ _ K) (prior_limit ka Q R K H L)) as B.
 unfold passAt. rewrite starting_at by exact K.
 change (0<=exitPay ka Q (markerAt 2 Q)<=M2K ka)%Z.
 rewrite <-mark_out by exact K.
 assert (J:markerAt 2 Q<=Q) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 pose proof (current_band ka Q _ _ K J B (le_n _)) as Y.
 split;[|exact (band_max _ _ Y)].
 pose proof (proj1 Y) as T. unfold lo2K in T. unfold mark. lia.
Qed.
End Line.
End lin3h17_e549_bounds.

Module lin3h16_e513_seed.
Import lin3e223_place lin3h15_base lin3h16_e507_seq lin3h16_e512_turn lin3h16_e513_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque fee.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Definition firstRow ka j := lastRow ka 0 (N.of_nat (j-2)).
Lemma first_shape ka j :
 firstRow ka j=(2,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka 0),Some (lock ka 0 j)).
Proof. exact (last_shape ka 0 (N.of_nat (j-2))). Qed.
End Line.
End lin3h16_e513_seed.

Module lin3h17_e557_band.
Import lin3e530_ledger lin3e259_index lin3e38_fin lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay lin3h17_e546_order
 lin3h17_e546_gate lin3h17_e549_bounds.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation old_order := (@lin3h17_e546_order.old_order LINE_).
Local Notation starting_at := (@lin3h15_e504_hist.starting_at LINE_).
Local Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds LINE_).
Lemma actual_range ka q m R :
 (4<=ka)%nat -> (q<=R)%nat -> rootLimit ka R -> m=markerAt 2 q ->
 0<=exitPay ka q m<=M2K ka.
Proof.
 intros K Q L M. pose proof (dated_bounds _ _ _ _ K Q L M) as B.
 unfold passAt in B. rewrite starting_at in B by exact K. exact B.
Qed.
Definition gateRange ka (d:nat) :=
 let y:=exitPay ka in
 0<=y (2*d)%nat d /\
 0<=y (2*d+1)%nat (S d)<=y (2*d+3)%nat (S (S d)) /\
 y (2*d+1)%nat (S d)<=M2K ka /\
 0<=y (2*d+2)%nat (S d)<=M2K ka /\
 0<=y (2*d+3)%nat (S (S d))<=M2K ka.
Lemma at_four ka d :
 (4<=ka)%nat -> rootLimit ka (2*d+3) -> gateRange ka d.
Proof.
 intros K L.
 assert (B:forall q m,(q<=2*d+3)%nat -> m=markerAt 2 q ->
     0<=exitPay ka q m<=M2K ka).
 { intros q m Q M. exact (actual_range _ _ _ _ K Q L M). }
 assert (O:exitPay ka (2*d+1) (S d)<=exitPay ka (2*d+3) (S (S d))).
 { rewrite <-!mark_out by exact K. unfold mark. rewrite !written_value by lia.
   apply old_order;lia. }
 unfold gateRange. cbv zeta. split.
 - exact (proj1 (B (2*d)%nat d ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia))).
 - destruct (B (2*d+1)%nat (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)).
   split;[split;assumption|]. split;[assumption|]. split;apply B;try lia;unfold markerAt;cbn [Nat.sub Nat.add];[apply (Nat.div_unique _ _ _ 1)|apply (Nat.div_unique _ _ _ 0)];lia.
Qed.
End Line.
End lin3h17_e557_band.

Module lin3e557_band.
Local Open Scope nat_scope.
Notation actual_range := (@lin3h17_e557_band.actual_range false).
Notation gateRange := (@lin3h17_e557_band.gateRange false).
Notation at_four := (@lin3h17_e557_band.at_four false).
End lin3e557_band.

Module lin3h17_e557_hit.
Import lin3e41_tow lin3e229_hit lin3e271_full lin3e42_fast lin3e255_tick lin3e257_measured lin3e223_place lin3h15_base lin3h15_e505_pay
 lin3h16_e512_hit lin3h16_e507_seq lin3h17_e557_band lin3h17_e516_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation rise_mark := (@lin3h17_e516_origin.rise_mark LINE_).
Lemma long_hit ka d x :
 (4<=ka)%nat -> gateRange ka d ->
 hitValue (upperP ka) x (Z.of_N (fee ka d))=realHit ka d x.
Proof.
 intros K (_ & (B & _) & _ & (C & _) & _).
 change (hitValue (dP (lowD ka 3)) x
    (Z.of_N (train_cost (dP (lowD ka 3)) (exitPay ka (2*d+1) (S d)) (exitPay ka (2*d+2) (S d))))=realHit ka d x).
 rewrite (train_price (lowD ka 3) _ _ (root_ok ka ltac:(lia)) B C).
 change (dP (lowD ka 3)) with (upperP ka).
 rewrite hit_closed by (exact (proj1 (regA_PL ka 1 ltac:(lia)))).
 replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
 rewrite !rise_mark by exact K. reflexivity.
Qed.
End Line.
End lin3h17_e557_hit.

Module lin3e557_hit.
Import lin3e41_tow lin3e229_hit lin3e271_full lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Notation long_hit := (@lin3h17_e557_hit.long_hit false).
Lemma cost_floor f b c : LvD f -> 0<=b -> 0<=c ->
 (4100<=train_cost (dP f) b c)%N.
Proof.
 intros D B C. apply N2Z.inj_le. rewrite train_price by assumption.
 destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
 set (P:=dP f) in *. fold (tollL P) in A.
 unfold hitCost. lia.
Qed.
End lin3e557_hit.
