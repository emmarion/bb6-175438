(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin
 e38_to_e38_fin e39_to_w48_pow e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e495_to_e498_short e508_to_e510_size e83_to_e105_model
 e89_to_e493_accept.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3x15_pay.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e510_spans lin3h15_base lin3e511_price
 lin3e28_cert lin3e531_accept lin3e224_cross lin3e20_zone lin3e223_place lin3e481_width lin3e93_sweep lin3h16_e511_scale
 lin3h16_e512_hit lin3e9_inv.
Section Line.
Import lin3e493_match lin3e512_head lin3e510_cert lin3h16_e511_rem.
Context {LINE_ : Line}.
Local Notation weight_size := (@lin3h16_e511_scale.weight_size LINE_).
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation paid_low := (@lin3h16_e511_rem.paid_low LINE_).
(* At the root the price has coefficients 3185 and 16000.
   Keep the full combined weight unless all its digits vanish. *)
Definition combined d := weight d (S d)+4*weight (S d) (S d).
Lemma root_fit k d : (4<=k)%nat ->
 let r:=contactWidth k (spanT d) 7 (widthR (spanT (S d))) in
 exists t w, contactFit 7 3 3185 16000 k t r w /\
   exists z, combined d=w+z*mZ (k+r-1).
Proof.
 intros K. pose proof origin_range as O.
 destruct (weight_size d (S d) ltac:(lia)) as ([a A] & [b B] & L & M).
 destruct (weight_size (S d) (S d) ltac:(lia)) as ([c C] & [e E] & L' & M').
 assert (D:exists v,combined d=v*p4 (spanT d)).
 { exists (b+4*e*p4 8). unfold combined. rewrite B,E.
   replace (spanT (S d)) with (8+spanT d)%nat by (unfold spanT;lia).
   rewrite quad_plus. ring. }
 destruct D as [v V]. unfold contactWidth.
 destruct (Nat.leb_spec (k+7) (spanT d)) as [H|H].
 - exists 7%nat,0. split.
   + unfold contactFit,seedRoom. change (p4 7) with 16384.
     repeat split;try lia;exists 0;ring.
   + exists (v*p4 (spanT d-(k+7))). unfold mZ. replace (S (k+7-1)) with (k+7)%nat by lia.
     rewrite <-p4_eq,V,Z.add_0_l,<-Z.mul_assoc,<-quad_plus. f_equal. f_equal. lia.
 - exists (spanT d-7)%nat,(combined d). split;[|exists 0;ring].
   split;[unfold widthR,spanT in *;lia|]. split.
   + right. apply wide_credit. unfold widthR,spanT in *;lia.
   + split;[exists (3*a+12*c);unfold combined;lia|]. split.
     * exists (v*p4 7). rewrite V,<-Z.mul_assoc,<-quad_plus. f_equal. f_equal. unfold spanT;lia.
     * pose proof (quad_le (widthR (spanT d)) (widthR (spanT (S d))) ltac:(unfold widthR,spanT;lia)).
       assert (65536<=p4 (widthR (spanT (S d)))) by exact (quad_le 8 (widthR (spanT (S d))) ltac:(unfold widthR;lia)).
       unfold combined;lia.
Qed.
Lemma root_hit k d x h w y :
 (4<=k)%nat -> (2*S h<=P0K k)%nat ->
 (exists z,combined d=w+z*mZ h) ->
 15*Z.of_N y=3185+87*w+p4 k*(16000+30*w) ->
 (realHit k d x) mod mZ h=Z.of_N y mod mZ h.
Proof.
 intros K H [z Z] Y. unfold realHit. change (mZ h) with (4^Z.of_nat (S h)).
 rewrite <-(p4_eq (S h)),hit_low by (unfold upperP,Pnx,PK;lia). rewrite p4_eq.
 destruct (paid_low k d (S d) h K H) as [a A].
 destruct (paid_low k (S d) (S d) h K H) as [b B].
 apply (cancel15 _ _ _ (a+4*b-z*(87+30*p4 k))).
 replace w with (combined d-z*mZ h) in Y by lia.
 pose proof (upper_level k ltac:(lia)) as P.
 unfold fixedFee,comp in A,B. unfold combined in Y. rewrite (p4_eq (S h)) in A,B.
 unfold mZ in Y |- *. ring_simplify in A. ring_simplify in B. ring_simplify in Y.
 ring_simplify. lia.
Qed.
Theorem all_payment ka d x : (4<=ka)%nat -> 0<=realHit ka d x ->
 let h:=payWidth ka d in winC (qHigh ka) h h 3 (Z.to_N (realHit ka d x) mod 4^N.of_nat (S h))=true.
Proof.
 intros K X h. unfold payWidth in h. set (n:=qHigh ka).
 destruct (root_fit ka d K) as (t & w & F & Z).
 pose proof F as ((D & T & B) & _ & _ & _ & W & _).
 fold h in Z.
 assert (R:(ka+6<=h)%nat) by (unfold h,payWidth in *;lia).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (S1:8*Z.of_nat n+7<=p4 h).
 { pose proof (quad_le _ _ R) as Q. rewrite quad_plus in Q. change (p4 6) with 4096 in Q.
   unfold n,qHigh;lia. }
 assert (S2:60*Z.of_nat n+105<=p4 ka*(16000+30*w)).
 { pose proof (quad_pos ka). unfold n,qHigh;nia. }
 destruct (two_words ka _ _ _ 7 3 3185 16000 1 n h eq_refl K F
   ltac:(unfold n,qHigh,upperP,Pnx,PK,h,payWidth;lia) S1 S2)
   as (y & E & C & (H & J) & (G & L & U) & Low & Y & A).
 fold h in C,H,J,U,Y,A,Low.
 rewrite (mod_price _ _ h X (root_hit ka d x h w y K ltac:(lia) Z E) ltac:(clear - U;lia)).
 assert (D0:((y+1) mod 4=0)%N) by exact (proj1 (Low 1%nat 1%N ltac:(lia))).
 refine (quarter_win 3 n h h y ltac:(lia) J G ltac:(lia) U D0 A Y _).
 apply carry_head;try assumption.
 - rewrite Nat2N.inj_succ,N.pow_succ_r' in U;clear - L U;lia.
 - exact (proj2 (Low 5%nat 0%N ltac:(lia))).
 - clear - U L;lia.
 - unfold n,qHigh;lia.
Qed.
End Line.
End lin3x15_pay.

Module lin3h17_e595_range.
Import lin3e41_tow lin3e229_hit lin3e288_reserve lin3e42_fast lin3e288_class lin3e257_gate lin3e224_cross lin3e255_tick lin3e38_fin lin3e223_place
 lin3e274_return lin3e557_hit lin3e513_tight lin3e93_sweep lin3h15_base lin3h15_e505_pay lin3h16_e512_hit lin3h16_e507_seq lin3h17_e557_band
 lin3h17_e516_origin lin3h17_e557_hit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation rise_mark := (@lin3h17_e516_origin.rise_mark LINE_).
Local Notation long_hit := (@lin3h17_e557_hit.long_hit LINE_).
Lemma regular_lands ka d :
 (4<=ka)%nat -> gateRange ka d ->
 let x:=exitPay ka (2*d+3) (S (S d)) in
 lin3e526_child.route (upperP ka) x (fee ka d) /\ 4*hitValue (upperP ka) x (Z.of_N (fee ka d))<=p4 (qHigh ka).
Proof.
 intros K T x. pose proof (long_hit ka d x ltac:(lia) T) as E.
 pose proof T as (_ & B & _ & [C U] & [_ W]).
 pose proof (max_width _ (root_ok ka ltac:(lia))) as M.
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
 fold (realHit ka d x) in A.
 apply lin3e582_route.accepted_route.
 - split;[rewrite E;exact (proj1 A)|exact I].
 - set (h:=lin3h16_e512_hit.payWidth ka d).
   rewrite E. exists h,h,3%nat. apply orb_true_iff. left. apply orb_true_iff. left.
   exact (@lin3x15_pay.all_payment LINE_ ka d x K (proj1 A)).
Qed.
End Line.
End lin3h17_e595_range.
