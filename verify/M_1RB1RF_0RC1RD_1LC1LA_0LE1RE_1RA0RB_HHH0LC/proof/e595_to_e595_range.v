(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e33_to_e509_amount e35_to_e702_origin
 e38_to_e38_fin e39_to_w48_pow e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e495_to_e498_short e508_to_e510_size e83_to_e105_model
 e89_to_e493_accept.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3h17_e595_gate.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e83_law lin3e92_crossz lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e493_match
 lin3e511_price lin3e507_bit lin3e507_bill lin3e512_hit lin3e224_cross lin3e557_words lin3e93_sweep lin3h15_base lin3h16_e507_bill lin3h16_e511_scale
 lin3h16_e511_rem lin3h16_e512_hit lin3e512_cert lin3e482_checkwin.
Theorem regular_test ka :
 (4<=ka)%nat ->
 let h:=fixedWidth ka in
 wquick (N.of_nat (qHigh ka)) h h 3 (fixedHit ka)=true.
Proof.
 intros K h. destruct (fixed_words ka ltac:(lia)) as (B & C & D & E & F & G).
 pose proof (fixed_amount ka ltac:(lia)) as A.
 pose proof (upper_level ka ltac:(lia)) as V.
 assert (J:Z.of_nat ka<=p4 ka).
 { clear - K. clear K. induction ka as [|ka IH];[change (p4 0) with 1;lia|].
   rewrite quad_step. pose proof (quad_pos ka). lia. }
 assert (Q:Z.of_N (N.of_nat (qHigh ka))=2*Z.of_nat (upperP ka)+4).
 { unfold qHigh. lia. }
 apply higher_prices;try assumption.
 - unfold h,fixedWidth;lia.
 - unfold h,fixedWidth;lia.
 - unfold qHigh;lia.
 - unfold qHigh,h,fixedWidth. lia.
 - apply N2Z.inj_le. rewrite radix_Z,N2Z.inj_add,N2Z.inj_mul,Q.
   replace h with (ka+6)%nat by (unfold h,fixedWidth;lia).
   rewrite quad_plus. change (p4 6) with 4096. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,Q. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation charge_value := (@lin3h16_e507_bill.charge_value LINE_).
Local Notation weight_shape := (@lin3h16_e511_scale.weight_shape LINE_).
Local Notation paid_low := (@lin3h16_e511_rem.paid_low LINE_).
Local Notation comp_next := (@lin3h16_e512_hit.comp_next LINE_).
Lemma regular_residue ka d :
 (4<=ka)%nat -> (ka+7<=spanT d)%nat ->
 charge ka d (ka+7)=Z.of_N (fixedHit ka).
Proof.
 intros L D.
 assert (W:(2*(ka+7)<=P0K ka)%nat) by (pose proof (pK_big ka ltac:(lia));unfold PK,pK in *;lia).
 destruct (paid_low ka d (S d) (ka+7) L W) as [z B].
 destruct (paid_low ka (S d) (S d) (ka+7) L W) as [t C]. rewrite comp_next in C.
 destruct (proj2 (weight_shape d (S d))) as [v V].
 replace (spanT d) with ((ka+7)+(spanT d-(ka+7)))%nat in V by lia.
 rewrite quad_plus in V. set (w:=v*p4 (spanT d-(ka+7))) in *.
 assert (E:weight d (S d)=p4 (ka+7)*w) by (unfold w;rewrite V;ring).
 pose proof (combine_hit _ _ (weight d (S d)) _ _ _ _ _ (upper_level ka ltac:(lia)) B C) as H.
 rewrite E in H.
 pose proof (fixed_amount ka ltac:(lia)) as A.
 rewrite <-(charge_value ka d _ 0 L W). unfold realHit.
 rewrite hit_low by (unfold upperP,Pnx,PK;lia).
 pose proof (proj1 (fixed_words ka ltac:(lia))) as S0. apply N2Z.inj_lt in S0.
 rewrite radix_Z,N2Z.inj_mul in S0.
 replace (S (fixedWidth ka)) with (ka+7)%nat in S0 by (unfold fixedWidth;lia).
 symmetry. rewrite <-(Z.mod_small (Z.of_N (fixedHit ka)) (p4 (ka+7)) ltac:(lia)) at 1.
 symmetry. replace (ka+7)%nat with (S (ka+6)) by lia.
 rewrite p4_eq. apply (cancel15 _ _ _
   (z+4*t-(1+4*lam2)*w*(87+30*p4 ka))).
 unfold mZ. rewrite <-p4_eq. replace (S (ka+6)) with (ka+7)%nat by lia.
 ring_simplify in H. ring_simplify. lia.
Qed.
Theorem regular_accepts ka d :
 (4<=ka)%nat -> (ka+7<=spanT d)%nat ->
 accepts ka d (fixedWidth ka) (fixedWidth ka) 3=true.
Proof.
 intros K D. unfold accepts.
 replace (S (fixedWidth ka)) with (ka+7)%nat by (unfold fixedWidth;lia).
 rewrite regular_residue,N2Z.id by assumption.
 replace (Z.to_N (2*sizeZ ka+4)) with (N.of_nat (qHigh ka)) by
   (rewrite <-size_value by lia;unfold qHigh;lia).
 apply regular_test. lia.
Qed.
End Line.
End lin3h17_e595_gate.

Module lin3x15_pay.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e35_hcr lin3e83_law lin3e92_crossz lin3e512_cert lin3e557_words lin3h15_base lin3e511_price
 lin3e507_bit lin3e224_cross lin3s7_blk lin3e20_zone lin3e223_place lin3e481_width lin3e93_sweep lin3h16_e507_bill lin3h16_e511_scale lin3h16_e512_hit
 lin3h16_e512_size lin3h16_e512_words lin3h16_e512_guard lin3h17_e595_gate.
Section Line.
Context {LINE_ : Line}.
Lemma wide_room t : (12<=t)%nat -> 240*Z.of_nat (8*t+96)<=p4 t.
Proof.
 intro H. induction H as [|t H IH].
 - change (p4 12) with 16777216. lia.
 - rewrite quad_step. lia.
Qed.
Definition spanV ka d := (7<=ka /\ spanT d<ka+7)%nat.
Local Notation weight_shape := (@lin3h16_e511_scale.weight_shape LINE_).
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation carry_room := (@lin3h16_e512_size.carry_room LINE_).
Local Notation carry_residue := (@lin3h16_e512_hit.carry_residue LINE_).
Local Notation regular_accepts := (@lin3h17_e595_gate.regular_accepts LINE_).
Lemma carry_amount ka d : spanV ka d ->
 exists y:N, 15*Z.of_N y=carryA d+p4 ka*carryB d /\
 4*Z.of_nat (qHigh ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+height d).
Proof.
 unfold spanV,spanT. intro K. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 destruct (weight_shape d (S d)) as [[b E] _].
 set (x:=1279+3200*Z.of_N (lK ka)+(1+4*lam2)*b*(87+30*p4 ka)).
 assert (A:15*x=carryA d+p4 ka*carryB d).
 { unfold x,carryA,carryB,raised. rewrite E. ring_simplify. lia. }
 destruct (carry_room d) as (C & D & F & G).
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (qHigh ka)+7<=x) by (unfold qHigh;(clear - A C F P;nia)).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). repeat split;try assumption;(clear - A D F G P x; nia).
Qed.
Lemma height_space ka d : spanV ka d ->
 (2*(ka+height d)<=P0K ka /\ 3*(ka+height d-1)+2<=qHigh ka)%nat.
Proof.
 unfold spanV,spanT. intro K. pose proof (pK_big ka ltac:(lia)).
 unfold qHigh,upperP,Pnx,PK,height,widthR,spanT,pK in *. lia.
Qed.
Lemma carry_words ka d y :
 spanV ka d ->
 15*Z.of_N y=carryA d+p4 ka*carryB d ->
 let h:=(ka+height d-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 1024=256)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-12) h).
Proof.
 intro K. pose proof origin_range as OR_. unfold spanV in K. apply (@lin3h16_e512_words.carry_any LINE_);[lia|].
 set (t:=Nat.min (spanT d) ka). assert (T0:(12<=t /\ spanT d<=t+6)%nat) by (unfold t,spanT in *;lia).
 pose proof (wide_room t (proj1 T0)). unfold height,widthR. lia.
Qed.
Theorem carry_accepts ka d : spanV ka d ->
 let h:=lin3h16_e512_guard.witness ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intros K h. destruct (height_space ka d K) as [T J]. fold (lin3h16_e512_guard.witness ka d) h in J.
 destruct (carry_amount ka d K) as (y & E & L & U).
 assert (H:(4<=h)%nat) by (unfold h,lin3h16_e512_guard.witness,height,widthR;lia).
 assert (I:(S h=ka+height d)%nat) by (unfold h,lin3h16_e512_guard.witness,height,widthR;lia).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,I. exact U. }
 destruct (carry_words ka d y K E M) as (R & D & A & B & C).
 unfold spanV,spanT in K.
 assert (V:(2*S h<=P0K ka)%nat) by (clear - D H I K T h;lia).
 split;[exact V|]. unfold accepts. rewrite (carry_residue ka d (S h) (Z.of_N y) ltac:(clear - K;lia) V E),I.
 rewrite Z.mod_small by (clear - D H I J K L U h;lia). rewrite N2Z.id.
 replace (Z.to_N (2*sizeZ ka+4)) with (N.of_nat (qHigh ka)) by
   (rewrite <-size_value by (clear - K; lia);unfold qHigh;(clear - D H K h; lia)).
 apply higher_prices;try assumption;try (clear - H J L;lia).
 apply N2Z.inj_le. rewrite radix_Z,N2Z.inj_add,!N2Z.inj_mul,nat_N_Z.
 rewrite <-I,quad_step in U. change (Z.of_N 8) with 8. change (Z.of_N 7) with 7. clear - D H L U h;lia.
Qed.
Definition payWidth ka d :=
 if Nat.leb (ka+7) (spanT d) then fixedWidth ka else lin3h16_e512_guard.witness ka d.
Theorem all_payment ka d : (4<=ka)%nat ->
 let h:=payWidth ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intros K. unfold payWidth. destruct (Nat.leb_spec (ka+7) (spanT d)) as [D|D].
 - split;[|exact (regular_accepts _ _ K D)].
   pose proof (pK_big ka ltac:(lia)). unfold fixedWidth,pK in *. lia.
 - assert (K7:(7<=ka)%nat) by (pose proof origin_range as OR_;unfold spanT in D;clear - OR_ D;lia). exact (carry_accepts ka d (conj K7 D)).
Qed.
End Line.
End lin3x15_pay.

Module lin3h17_e595_range.
Import lin3e41_tow lin3e229_hit lin3e288_reserve lin3e42_fast lin3e288_class lin3e257_gate lin3e224_cross lin3e255_tick lin3e38_fin lin3e223_place
 lin3e274_return lin3e557_hit lin3e513_tight lin3e93_sweep lin3h15_base lin3h15_e505_pay lin3h16_e507_bill lin3h16_e507_seq lin3h17_e557_band
 lin3h17_e516_origin lin3h17_e557_hit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation charge_window := (@lin3h16_e507_bill.charge_window LINE_).
Local Notation rise_mark := (@lin3h17_e516_origin.rise_mark LINE_).
Local Notation long_hit := (@lin3h17_e557_hit.long_hit LINE_).
Lemma regular_lands ka d :
 (4<=ka)%nat -> gateRange ka d ->
 let x:=exitPay ka (2*d+3) (S (S d)) in
 let h:=lin3x15_pay.payWidth ka d in
 lands (root ka h h 3) x (fee ka d) /\ 4*hitValue (upperP ka) x (Z.of_N (fee ka d))<=p4 (qHigh ka).
Proof.
 intros K T x h. pose proof (long_hit ka d x ltac:(lia) T) as E.
 pose proof T as (_ & B & _ & [C U] & [_ W]).
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 pose proof (hit_band (upperP ka) _ _ x (proj1 (regA_PL ka 1 ltac:(lia))) B C
    ltac:(lia) ltac:(unfold x;lia)) as A.
 assert (I:4*hitValue (upperP ka) x (Z.of_N (fee ka d))<=p4 (qHigh ka)).
 { rewrite E. unfold realHit. apply tight_hit;[exact (proj1 (regA_PL ka 1 ltac:(lia)))| | |unfold x;lia].
   - pose proof (proj1 B) as X. replace (2*d+1)%nat with (S d+d)%nat in X by lia. rewrite rise_mark in X by lia. exact X.
   - replace (2*d+2)%nat with (S d+S d)%nat in C by lia. rewrite rise_mark in C by lia. exact C. }
 split;[|exact I].
 replace (2*d+1)%nat with (S d+d)%nat in A by lia.
 replace (2*d+2)%nat with (S d+S d)%nat in A by lia.
 rewrite !rise_mark in A by exact K.
 fold (realHit ka d x) in A. destruct (@lin3x15_pay.all_payment LINE_ ka d K) as (L & H).
 unfold lands. cbv zeta.
 change (dP (root ka h h 3)) with (upperP ka).
 rewrite E. split;[exact (proj1 A)|]. split;[exact (proj2 A)|].
 exact (eq_trans (charge_window ka d h h 3 x K L (proj1 A)) H).
Qed.
Lemma regular_gate ka d G :
 (4<=ka)%nat -> gateRange ka d -> rich (upperP ka) G ->
 let y:=exitPay ka in let x:=y (2*d+3)%nat (S (S d)) in
 (4100<=fee ka d)%N /\
 exists h, enough (root ka h h 3) x (fee ka d)
   (save (upperP ka) G (y (2*d)%nat d) (y (2*d+1)%nat (S d))).
Proof.
 intros K R F y x.
 pose proof (proj1 (regular_lands _ _ K R)) as L. set (h:=lin3x15_pay.payWidth ka d) in *.
 destruct R as (A & [B _] & Y & [C _] & [X _]).
 assert (D:LvD (root ka h h 3)) by (apply root_ok;lia).
 pose proof (max_width _ D) as M. change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 pose proof (regA_PL ka 1 ltac:(lia)) as S0.
 split;[exact (cost_floor _ _ _ D B C)|].
 exists h. split;[exact L|]. split.
 - exact (rich_gap (upperP ka) G (y (2*d)%nat d) (y (2*d+1)%nat (S d)) S0 F A ltac:(unfold y;lia)).
 - exact (return_reserve (upperP ka) (M2K ka) x (fee ka d) S0 M X (proj1 (proj2 L))).
Qed.
End Line.
End lin3h17_e595_range.

Module lin3e595_range.
Local Open Scope nat_scope.
Notation regular_lands := (@lin3h17_e595_range.regular_lands false).
Notation regular_gate := (@lin3h17_e595_range.regular_gate false).
End lin3e595_range.
