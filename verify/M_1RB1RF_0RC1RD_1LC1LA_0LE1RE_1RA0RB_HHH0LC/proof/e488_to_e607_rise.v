(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e111_conv_to_int e137_to_e293_walk e197_to_e356_size e206_to_e482_bill
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin
 e360_to_e496_extra e37_to_e127_toti e481_to_e597_fixed e481_to_xu7_next e482_to_e575_prices e488_parts_to_res e494_to_h10_route e508_to_e510_size
 e74_to_e96_ind e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e488_link.
Import lin3e35_kap lin3e35_hcr lin3e482_checkwin lin3e485_clock lin3e222_guard lin3e481_width lin3e28_cert lin3e488_res lin3e482_digits lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma compact_size ka : 4<=ka ->
 N.of_nat (child_size ka)=Z.to_N (92*((p4 ka-1)/3)+24).
Proof.
 intro K. pose proof (size_eq ka ltac:(lia)).
 pose proof (lK_Z ka ltac:(lia)). rewrite p4_eq in *. lia.
Qed.
Theorem compact_window ka j : 4<=ka -> 2*S j<=P0K ka -> 4100<=reserve10 ka ->
 (0<childTest ka 10 3 (reserve10 ka))%Z ->
 winC (child_size ka) (ka+4) j 0
  (Z.to_N (childTest ka 10 3 (reserve10 ka)) mod 4^N.of_nat (S j))=arith_test ka j.
Proof.
 intros K J W A. pose proof (child_residue ka (S j) K J W) as T.
 unfold arith_test. rewrite numeric_width,compact_size by exact K.
 rewrite <-T,Z2N.inj_mod by (rewrite ?p4_eq;try (clear - A;lia);apply Z.pow_nonneg;lia).
 rewrite <-(radix_Z (S j)). rewrite N2Z.id. reflexivity.
Qed.
End lin3e488_link.

Module lin3e492_cycle.
Import lin3e35_kap lin3e35_hcr lin3e36_res lin3e92_inv lin3e482_bill lin3e222_guard lin3e37_winc lin3e37_lean lin3e492_rem lin3e94_reg lin3e482_digits
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma balance_cycle M b x y t l p u a d h r :
 3*b=96*(M*h)-45*p-78 ->
 3*p=46*u-16 ->
 15*x=107-1010*u-1021*r+M*a ->
 15*y=107-1010*u-256*(1021*r)+M*d ->
 l=128*(M*h)*t+b-(128*(M*h)+1)*x-4*y ->
 exists z,15*l=1600*u+275+1021*1025*r+M*z.
Proof.
 intros H P X Y L. exists (480*h+1920*h*(t-x)-a-4*d).
 ring_simplify. ring_simplify in L. lia.
Qed.
Local Opaque Z.of_nat N.of_nat lin3e93_sweep.p4 lin3e35_kap.P0K.
Theorem cycle_digits ka i j g w : (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 (2<=j)%nat -> expOK i j -> Z.of_nat g=cycleGap ka i j ->
 childTest ka (i+6) (S (S j)) g mod p4 w=cycle_res ka i j w.
Proof.
 intros K W J E G.
 assert (E1:expOK (i+2) (S j)) by (unfold expOK in *;lia).
 destruct (rem_digits ka (i+2) (S j) w K W ltac:(lia) E1) as [a A].
 destruct (rem_digits ka (i+4) (S j) w K W ltac:(lia) ltac:(unfold expOK in *;lia)) as [d D].
 replace (i+4)%nat with (i+2+2)%nat in D by lia.
 rewrite (Yq_i2 ka K (i+2)%nat (S j) ltac:(lia) E1) in D.
 rewrite (Yq_next ka K i j J E) in A,D.
 replace (i+2+2)%nat with (i+4)%nat in D by lia.
 assert (P:3*Z.of_nat (PK ka)=46*p4 ka-16).
 { pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)). unfold PK. rewrite p4_eq. lia. }
 destruct (factor4 w (PK ka) ltac:(unfold PK;lia)) as [h H].
 pose proof (Br_K ka K) as B. rewrite H in B.
 unfold cycle_res.
 assert (L:childTest ka (i+6) (S (S j)) g=
   128*(p4 w*h)*remT ka (i+6) (S (S j))+
    (PEK ka+PE8K ka-OGK ka+KKv ka+UKKv ka+8)-
    (128*(p4 w*h)+1)*remT ka (i+2) (S j)-4*remT ka (i+4) (S j)).
 { unfold childTest. rewrite G. unfold cycleGap. rewrite H. ring. }
 destruct (balance_cycle _ _ _ _ _ _ _ _ _ _ _ _ B P A D L) as [z Z]. exact (residue15 _ _ _ z Z).
Qed.
Local Transparent Z.of_nat N.of_nat lin3e93_sweep.p4 lin3e35_kap.P0K.
End lin3e492_cycle.

Module lin3e492_quick.
Import lin3e35_kap lin3e92_inv lin3e482_checkwin lin3e222_guard lin3e481_width lin3e28_cert lin3e488_link lin3e492_cycle lin3e482_digits lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem next_window ka i j g d :
 4<=ka -> 2*S (ka+d)<=P0K ka -> 2<=j -> expOK i j ->
 Z.of_nat g=cycleGap ka i j ->
 (0<=childTest ka (i+6) (S (S j)) g)%Z ->
 winC (child_size ka) (ka+4) (ka+d) 0
 (Z.to_N (childTest ka (i+6) (S (S j)) g) mod 4^N.of_nat (S (ka+d)))=
 next_test_at ka i j d.
Proof.
 intros K W J E G H.
 pose proof (cycle_digits ka i j g (S (ka+d)) ltac:(lia) W J E G) as T.
 unfold next_test_at. rewrite numeric_width,compact_size by exact K.
 rewrite <-T,Z2N.inj_mod by (rewrite ?p4_eq;try lia;apply Z.pow_nonneg;lia).
 rewrite <-(radix_Z (S (ka+d))). rewrite N2Z.id. reflexivity.
Qed.
End lin3e492_quick.

Module lin3e514_gate.
Import lin3e35_kap lin3e508_dist lin3e83_law lin3e92_crossz lin3e481_width lin3e488_link lin3e510_cert lin3e508_size lin3e482_checkwin lin3e93_sweep
 lin3e514_wide lin3e510_size lin3e482_digits.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma room_twice ka m : 8<=ka /\ 5<=m<=2*ka ->
 2*(ka+widthR m)<=P0K ka /\ 2*(ka+4)+(ka+widthR m-1)+2<=child_size ka.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)). unfold child_size,PK,widthR,pK in *. lia.
Qed.
(* The first contact and every subsequent stripe have the same two coefficients. *)
Theorem factor_window ka m f :
 8<=ka /\ 5<=m<=2*ka -> smallFactor m f ->
 let w:=ka+widthR m in
 2*w<=P0K ka /\
 wquick (Z.to_N (childN ka)) (ka+4) (w-1) 0
   (Z.to_N ((-lin3e481_mod.adjust w*(smallA f+p4 ka*smallB f)) mod p4 w))=true.
Proof.
 intros K J w.
 set (h:=ka+widthR m-1).
 assert (B:S h=w) by (unfold h,w,widthR;lia).
 destruct (room_twice ka m K) as [C D]. fold h in D. split;[exact C|].
 destruct (amount_child ka m f ltac:(lia) J) as (y & E & L & U).
 assert (Y:(Z.of_N y=(-lin3e481_mod.adjust w*(smallA f+p4 ka*smallB f)) mod p4 w)%Z).
 { rewrite <-(lin3e482_digits.residue15 w (Z.of_N y) _ 0 ltac:(rewrite Z.mul_0_r,Z.add_0_r;exact E)).
   symmetry. apply Z.mod_small. fold w in U. lia. }
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,B. exact U. }
 destruct (wide_words ka m f y K J E M) as (R & F & G).
 assert (P:(4*N.of_nat (child_size ka)+7<=y)%N).
 { unfold lin3e510_size.childN in L. rewrite (compact_size ka ltac:(clear - K;lia)).
   pose proof (quad_pos ka). clear - L H. lia. }
 rewrite <-Y,N2Z.id. unfold childN. rewrite <-compact_size by (clear - K;lia).
 change (w-1) with h.
 apply by_prices;try assumption.
 - unfold h,widthR. clear - K. lia.
 - unfold h,widthR. clear - K. lia.
 - clear - D. lia.
 - apply (proj2 (min_width ka (ka+4) ltac:(clear - K;lia))). lia.
Qed.
Theorem larger_child ka i j m :
 8<=ka /\ 5<=m<=2*ka -> 2<=j<=m -> i=m+2*j ->
 let d:=widthR m-1 in
 2*S (ka+d)<=P0K ka /\ next_test_at ka i j d=true.
Proof.
 intros K J I d.
 pose proof (factor_window ka m _ K (room_a m j J)) as H.
 unfold next_test_at,cycle_res. rewrite (splitY ka i m j (proj1 J) I).
 replace (ka+d) with (ka+widthR m-1) by (unfold d,widthR;lia).
 replace (S (ka+widthR m-1)) with (ka+widthR m) by (unfold widthR;lia).
 replace (1600*p4 ka+275+1021*1025*((87+30*p4 ka)*factorY m j))%Z with
   (smallA (1021*1025*factorY m j)+p4 ka*smallB (1021*1025*factorY m j))%Z
   by (unfold smallA,smallB;ring).
 exact H.
Qed.
End lin3e514_gate.

Module lin3e492_prove.
(* a=0 is the regular entry, a=1 the irregular one.  After three
   stripes the same indices govern every early return. *)
Import lin3e35_kap lin3e482_digits lin3e510_size lin3e514_gate.
Local Open Scope nat_scope.
Theorem first_tests ka a r : a<=1 -> 4+a<=ka -> r<=2 \/ 6-a+4*r<=2*ka ->
 exists d, 2*S (ka+d)<=P0K ka /\ next_test_at ka (12-3*a+8*r) (3-a+2*r) d=true.
Proof.
 intros A K R. destruct (le_lt_dec 8 ka) as [H|H].
 - exists (widthR (6-a+4*r)-1). apply (larger_child _ _ _ (6-a+4*r));lia.
 - assert (L:r<=2) by lia.
   set (d:=if a=?1 then 6 else if r=?1 then 9 else if r=?2 then 7 else 6).
   exists d. split;[apply fits_digits;unfold d;destruct (a=?1),(r=?1),(r=?2);lia|].
   assert (T:forallb (fun k=>next_test_at k (12-3*a+8*r) (3-a+2*r) d) (seq (4+a) (4-a))=true).
   { unfold d. destruct a as [|[|a]];[| |lia];destruct r as [|[|[|r]]];try lia;vm_compute;reflexivity. }
   rewrite forallb_forall in T. apply T,in_seq. lia.
Qed.
End lin3e492_prove.

Module lin3e492_up.
Import lin3r_rules lin3e482_digits lin3e35_kap lin3e213_pair lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child
 lin3e222_values lin3e492_quick lin3e492_band.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem tested_ascent ka i j d w rho m g l Xs r :
 (4<=ka)%nat -> (2<=j)%nat -> expOK i j -> (i+6<=12*ka)%nat ->
 (2*S (ka+d)<=P0K ka)%nat -> next_test_at ka i j d=true ->
 (4100<=w)%nat -> paidM ka (i+6) (S (S j)) rho m ->
 Z.of_nat w=cycleGap ka i j -> ccUK ka<=Z.of_nat g ->
 0<signedM ka (i+6) (S (S j)) w /\
 exists s n, childNumbers ka (i+6) (S (S j)) w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K J E I R T W M A G. assert (H:(3<=ka)%nat) by lia.
 destruct (cycle_bounds ka i j w K J E I A) as [L U].
 rewrite <-(next_window ka i j w d K R J E A L) in T.
 exact (carry_checked ka (i+6) (S (S j)) w rho m g l Xs r (ka+4) (ka+d) 0
    H W M L (child_edge ka _ L U) T G).
Qed.
End lin3e492_up.

Module lin3e500_join.
Import Individual62 lin3r_rules lin3e137_cnt lin3e360_open lin3e221_loop lin3e486_front lin3e496_relay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma four_from n Fb i : i+16<=cntA (S n) false ->
 from_index (S n) Fb (i+8)=four_pairs (level n) i (from_index (S n) Fb (i+16)).
Proof.
 intro I. unfold from_index.
 replace (cntA (S n) false-(i+8)) with (8+(cntA (S n) false-(i+16))) by lia.
 rewrite seq_app. replace (i+8+8) with (i+16) by lia.
 unfold four_pairs,two_in. cbn [seq List.map app].
 replace (i+6+2) with (i+8) by lia.
 replace (i+8+2) with (S (S (i+8))) by lia.
 replace (i+8+4) with (S (S (S (S (i+8))))) by lia.
 replace (S (S (i+8))+2) with (S (S (S (S (i+8))))) by lia.
 replace (S (S (S (S (i+8))))+2) with (S (S (S (S (S (S (i+8))))))) by lia.
 reflexivity.
Qed.
End lin3e500_join.

Module lin3e500_rise.
Import Individual62 lin3r_rules lin3e92_inv lin3e9_unit lin3e222_child lin3e224_class lin3e224_rear lin3e497_balance lin3e500_amount lin3e497_norm
 lin3e224_balance.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem saved_balance ka i t s m :
 (4<=ka)%nat -> (2*(2+t)+5<=i /\ i+14<=12*ka)%nat ->
 amount_ok ka i t -> carryData ka (i+8) (S (S t)) s m ->
 Z.of_nat (afterChild ka (saved_gap ka i t))-Z.of_N (bOf (above ka) s)=
 balanced ka (remT ka i (2+t)).
Proof.
 intros K H (L & T) C.
 destruct (direct_data ka (i+8) (S (S t)) s m K ltac:(lia) C) as (_ & _ & U).
 pose proof (affine_balance ka _ (remT ka (i+8) (2+S (S t))) _ ltac:(lia) T) as V.
 unfold saved_gap. rewrite (direct_rear ka (i+8) (S (S t)) _ K ltac:(lia) L).
 unfold balanced. rewrite <-(shift_direct ka i t ltac:(lia) ltac:(unfold expOK;lia)).
 clear - V U. lia.
Qed.
Local Open Scope nat_scope.
End lin3e500_rise.

Module lin3e502_tower.
Import Individual62 lin3e36_res lin3e36_resK lin3e484_both lin3e221_blocks lin3e494_front.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stripe_blocks ka i t nn : 3<=ka -> i0K ka<=i ->
 fitsK ka nn -> i-i0K ka+2<=nn -> stripe ka i t=blocks ka i t.
Proof.
 intros K I F J. pose proof (aligned_amount ka (i-i0K ka) nn K F J) as X.
 replace (i0K ka+(i-i0K ka)) with i in X by lia.
 unfold stripe,blocks,values,each. rewrite X. cbn [List.map]. rewrite map_map. reflexivity.
Qed.
End lin3e502_tower.

Module lin3e525_bridge.
Import lin3r_rules lin3e96_ind lin3e502_tower lin3e221_blocks lin3e223_eight lin3e224_rear lin3e360_open lin3e494_front lin3e223_return lin3e137_cnt
 lin3e223_cycle lin3e227_relay lin3e368_origin lin3e224_class lin3e221_next lin3e221_loop lin3e369_depth lin3e228_loop lin3e224_margin lin3e36_res
 lin3e36_resK lin3e92_crossz lin3e500_amount lin3e525_young lin3h05_origin.
Local Open Scope nat_scope.
Notation freeAt := lin3h05_origin.freeAt.
(* The five windows also fit at the first regular opening, Q=0 at level 4. *)
Lemma date_gatesO o n Q :
 let ka:=level n in 4+Q<=ka -> first_dateO o ka<=Q ->
 let i:=indexO o Q in let t:=countO o Q in let k:=pairsO o Q in
 i0K ka+4<=firstIndex o k /\ 2*k<=cntA (S n) o /\ relayIndex o k i /\
 gates ka i t /\ gates ka (nextEight i) (twoExtra t) /\ fitsK ka (pairBase ka o k+10).
Proof.
 intros ka K D i t k. apply correct_dateO in D.
 assert (B:window ka i t 5).
 { pose proof (pK_big ka ltac:(lia)).
   pose proof (pK_l ka). pose proof (lin3e36_res.lZ ka ltac:(lia)).
   unfold window,largeExp,margin,smallIndex,i,t,indexO,countO. destruct o;cbn [origin] in *;lia. }
 pose proof (window_checks ka i t 5 ltac:(lia) B) as C.
 assert (I:i0K ka+4<=firstIndex o k).
 { unfold firstIndex,k,pairsO,i0K. pose proof (Nat.Div0.mul_div_le ka 2). destruct o;cbn [origin] in *;lia. }
 split;[exact I|].
 split;[pose proof (kL_ge (S n));unfold cntA,k,pairsO;unfold ka,level in *;destruct o,(Nat.even (S n));cbn [origin];lia|].
 split;[exact (index_line o Q)|]. split;[|split;[|exact (window_both ka o _ _ _ 5 I (index_line o Q) B)]].
 - pose proof (proj1 (C 0 ltac:(lia))) as A. rewrite !Nat.add_0_r in A. exact A.
 - replace (twoExtra t) with (t+2*1) by (unfold twoExtra;lia). exact (proj1 (C 1 ltac:(lia))).
Qed.
Lemma same_leftO o n Fb Q :
 let ka:=level n in 4+Q<=ka -> first_dateO o ka<=Q ->
 let b:=indexO o Q+8 in let t:=S (S (S (S (countO o Q)))) in
 stripe ka (b+6) t=blocks ka (b+6) t /\
 from_index (S n) Fb (indexO o Q+16)=restAt ka o (cntA (S n) o) (pairsO o Q) (Lres (S n) Fb).
Proof.
 intros ka K D b t. destruct (date_gatesO o n Q K D) as (I & _ & S0' & _ & _ & F).
 fold ka in I,F. unfold relayIndex in S0'. split.
 - eapply stripe_blocks;[lia|unfold b;lia|exact F|unfold b,pairBase;lia].
 - unfold from_index,restAt. replace (indexO o Q+16) with (firstIndex o (pairsO o Q)) by exact (eq_sym S0').
   unfold firstIndex. replace (cntA (S n) false-(2*pairsO o Q+origin o)) with (cntA (S n) o-2*pairsO o Q)
     by (unfold cntA;destruct o,(Nat.even (S n));cbn [origin];lia). reflexivity.
Qed.
Lemma mature_atO o n Fb Q r c :
 let ka:=level n in 4+Q<=ka -> first_dateO o ka<=Q ->
 young n Fb (indexO o Q) (countO o Q) r c ->
 (exists s m, carryData ka (indexO o Q) (countO o Q) s m) ->
 matureO o n Fb Q r c.
Proof.
 intros ka K D (A & u & x & C & V & P) (s & m & E).
 destruct (date_gatesO o n Q K D) as (I & L & S0' & G & G1 & _).
 destruct (same_leftO o n Fb Q K D) as [T X]. pose proof (on_line o Q) as Ln.
 assert (Y:saved_gap ka (indexO o Q) (countO o Q)=newGap ka (indexO o Q+8) (S (S (countO o Q))) s m).
 { unfold saved_gap,newGap,upperReturn. rewrite (saved_exact ka (indexO o Q) (countO o Q) s m ltac:(lia)
     ltac:(unfold indexO,countO;destruct o;cbn [origin];lia) E). reflexivity. }
 fold ka in P,T,X. rewrite T,X,Y in P.
 refine (conj I (conj L (conj S0' (conj G (conj G1 _))))).
 exists s,m,u,x. exact (conj E (conj C P)).
Qed.
End lin3e525_bridge.

Module lin3e526_path.
Import lin3e502_date lin3e221_loop lin3e137_cnt lin3e96_ind lin3e221_blocks lin3e223_eight lin3e360_open lin3e230_enter lin3e494_front lin3e500_amount
 lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone lin3e223_place lin3e227_relay lin3e368_origin lin3e224_rear lin3e222_child lin3h05_origin
 lin3e525_bridge.
Local Open Scope nat_scope.
Local Opaque balanceAt btoks afterChild.
Definition freeLeftO o n Fb Q :=
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 let b:=i+8+6 in let a:=S (S (S (S t))) in
 if Q <? first_dateO o ka then ls (from_index (S n) Fb (i+16)) (btoks (stripe ka b a))
 else ls (restAt ka o (cntA (S n) o) (pairsO o Q) (Lres (S n) Fb)) (btoks (blocks ka b a)).
Lemma open_upO o n Fb R Q z c :
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 freeAtO o n Fb R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeftO o n Fb Q) u x Y (denZ (upperP ka) z R).
Proof.
 intros ka i t. unfold freeAtO,freeLeftO. fold ka i t.
 destruct (Q <? first_dateO o ka).
 - intros (_ & u & x & C & V & ->).
   exists u,x,(N.of_nat (afterChild ka (lin3e500_amount.saved_gap ka i t))).
   pose proof (proj1 C) as T. rewrite upperSize in T,V.
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in V. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
 - intros (_ & _ & _ & G & A & s & m & u & x & B & C & ->).
   assert (K:3<=ka) by (unfold ka,level;lia).
   pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
   pose proof (proj1 C) as T. rewrite upperSize in D,T.
   exists u,x,(N.of_nat (afterChild ka (newGap ka (nextEight i) (twoExtra t) s m))).
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in D. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
Definition freeLeft := freeLeftO false.
Lemma regular_left n Fb Q :
 let ka:=level n in first_date ka<=Q ->
 freeLeft n Fb Q=ls (restAt ka false (cntA (S n) false) (18+4*Q) (Lres (S n) Fb))
   (btoks (blocks ka (20+8*Q+8+6) (S (S (S (S (3+2*Q))))))).
Proof.
 intros ka L. unfold freeLeft,freeLeftO. fold ka. change (first_dateO false ka) with (first_date ka).
 rewrite (proj2 (Nat.ltb_ge _ _) L). reflexivity.
Qed.
Lemma free_up n Fb R Q z c :
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 freeAt n Fb R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeft n Fb Q) u x Y (denZ (upperP ka) z R).
Proof. exact (open_upO false n Fb R Q z c). Qed.
End lin3e526_path.

Module lin3e610_place.
Import lin3r_rules lin3d27_death lin3e13_turn lin3e20_asc lin3e223_place lin3e223_token lin3e486_front lin3e494_front lin3e494_place lin3e506_wipe
 lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_loop lin3e222_pair lin3e224_rear lin3e360_open
 lin3e500_amount lin3e500_join lin3e500_rise lin3e492_up lin3e92_inv lin3e93_sweep lin3e525_bridge lin3h05_origin lin3e368_origin lin3e492_prove.
Local Open Scope nat_scope.
Lemma place_returned_word ka b t X l r ts Bs out :
 4<=ka -> 2*(2+t)+5<=b+2<=12*ka -> 3*(2+t)<=b+2 ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (X-2)) *> out ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 lin3w_wipe.CHr (ls (ls (two_in ka b l) (btoks (stripe ka b t))) (btoks Bs))
      [] ts r -[tm]->+ placed ka i (S t) l w out.
Proof.
 intros K F J U V GE Gap i w.
 pose proof (btoks_ge2 Bs GE) as OK.
 pose proof (walk_blocks Bs ts r V GE) as Side. rewrite Gap in Side.
 destruct (place_under ka b t X l out _ ts r K F J U OK V Side) as (T & _ & P).
 split;[exact T|]. rewrite !lin3d27_death.CHr_ls. exact P.
Qed.
Definition returnPoint_word n Fb b u Bs ts r :=
 lin3w_wipe.CHr
   (ls (ls (from_index (S n) Fb (b+8)) (btoks (stripe (level n) (b+6) (S (S u))))) (btoks Bs))
   [] ts r.
(* At Q=0 the word is the opening token, at later dates it ends an ascent.
   The same return builds the first mature state on the boundary date. *)
Theorem shift_return_word o n Fb Q s m Bs ts r R z :
 let ka:=level n in let b:=indexO o Q in let u:=countO o Q in
 let out:=denZ (upperP ka) z R in
 4+origin o<=ka -> Q<=first_dateO o ka ->
 carryData ka b u s m -> lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 exists dst, returnPoint_word n Fb b u Bs ts r -[tm]->+ dst /\ freeAtO o n Fb R Q z dst.
Proof.
 intros ka b u out K0 Date C V GE Gap.
 assert (O:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Range:8*Q<=2*origin o+(ka-12)).
 { unfold first_dateO in Date. pose proof (Nat.Div0.mul_div_le (2*origin o+(ka-12)) 8). lia. }
 assert (K:4<=ka) by lia.
 set (j:=b+8). set (e:=S (S u)).
 assert (I:2*(2+u)+5<=b) by (unfold b,u,countO,indexO;lia).
 assert (J:b+14<=12*ka) by (unfold b,indexO;lia).
 assert (Tr:3*(2+e)+1<=j) by (unfold j,e,b,u,countO,indexO;lia).
 assert (Count:b+16<=cntA (S n) false).
 { pose proof (kL_ge (S n)). unfold cntA,b,indexO. unfold ka,level in *. destruct (Nat.even (S n));lia. }
 destruct (first_tests ka (origin o) (2+Q) O K0 ltac:(lia)) as (d & H & Test).
 replace (12-3*origin o+8*(2+Q)) with j in Test by (unfold j,b,indexO;lia).
 replace (3-origin o+2*(2+Q)) with (2+e) in Test by (unfold e,u,countO;lia).
 assert (D:2*(2+u)+5<=b /\ b+6<=12*ka) by lia.
 pose proof (amount_from_child ka b u s m K D C) as A.
 rewrite (saved_exact ka b u s m K D C) in Gap.
 set (l:=from_index (S n) Fb (b+16)).
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_returned_word ka (b+6) e (saved_amount ka b u) L r ts Bs out K
   ltac:(unfold e;lia) ltac:(unfold j in Tr;lia)
   (proj1 A) V GE Gap) as (F & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (lin3e494_cycle.early_cycle ka j e (lowerGap ka j e (saved_amount ka b u)) l out (upperP ka)
   K ltac:(unfold j,e;lia) ltac:(unfold j;lia) ltac:(lia) Z F)
   as ((W & G) & (B & _) & rho & a & Pay & Run).
 destruct (tested_ascent ka j (2+e) d (produced ka j e) rho a (saved_gap ka b u)
   l (stripe ka (j+6) (S (S e))) out K ltac:(clear - e;lia)
   ltac:(unfold expOK,j,e;(clear - I;lia)) ltac:(unfold j;(clear - J ka;lia)) H Test W Pay G B)
   as (_ & s' & x & C' & End).
 eexists. split.
 - unfold returnPoint_word. rewrite (four_from n Fb b Count).
   exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run End)).
 - unfold freeAtO. fold ka b u out. destruct (Q <? first_dateO o ka) eqn:Date1.
   2: apply Nat.ltb_ge in Date1;apply mature_atO;[fold ka;lia|exact Date1| |exists s,m;exact C].
   all: split;[exact (amount_from_child ka j e s' x K ltac:(unfold j,e;(clear - D J ka;lia)) C')|].
   all: exists s',x;exact (conj C' (conj (saved_balance ka b u s' x K (conj (proj1 D) J) A C') eq_refl)).
Qed.
End lin3e610_place.

Module lin3h07_shift.
Import lin3e36_resK lin3e137_cnt lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe
 lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3h05_origin lin3e373_lift lin3e228_loop lin3e369_depth lin3e526_path.
Local Open Scope nat_scope.
Definition budgetO (o:bool) n Q :=
 let ka:=level n in
 2*pairsO o (S Q)<=cntA (S n) o /\
 fitsK ka (pairBase ka o (pairsO o Q)+10) /\
 gates ka (indexO o Q+8*2) (countO o Q+2*2).
Theorem shift_budgetO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 first_dateO o ka<=Q ->
 budgetO o n Q -> gates ka b u -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka b u L D A C G V Gap.
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct D as (Count & F & B).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 pose proof (on_line o Q) as Ln.
 set (i:=indexO o Q) in *. set (t:=countO o Q) in *. set (k:=pairsO o Q) in *.
 assert (H:i0K ka+4<=firstIndex o k).
 { apply correct_dateO in L. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 replace (i+8*2) with (nextEight b) in B by (unfold nextEight,b;lia).
 replace (t+2*2) with (twoExtra u) in B by (unfold twoExtra,u;lia).
 unfold freeLeftO. fold ka i t k.
 rewrite (proj2 (Nat.ltb_ge _ _) L).
 assert (L1:first_dateO o (level n)<=S Q) by (fold ka;lia).
 replace (S (S (S (S t)))) with (twoExtra u) by (unfold u,twoExtra;lia).
 replace (i+8+6) with (b+6) by (unfold b;lia).
 rewrite Nk in Count.
 destruct (lift_saved_word n o k _ b u (Lres (S n) Fb) r s m ts Bs _
   H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A B C V G Gap) as (dst & Run & Rel).
 exists dst. split;[exact Run|].
 rewrite (free_mature o n Fb Rt (S Q) z dst L1).
 unfold matureO. rewrite Nk,Ni,Nt. fold i t k. fold ka.
 replace (nextEight i) with b by (unfold b,nextEight;lia).
 replace (twoExtra t) with u by (unfold u,twoExtra;lia).
 exact Rel.
Qed.
Theorem shift_matureO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 first_dateO o ka<=Q ->
 roomAtO o n Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka b u L [Count M] C G V Gap.
 assert (W:window ka (indexO o Q) (countO o Q) 2) by exact (conj (current_rangeO o ka Q L) (conj (le_n _) M)).
 assert (H:i0K ka+4<=firstIndex o (pairsO o Q)).
 { apply correct_dateO in L. unfold firstIndex,pairsO,i0K. pose proof (Nat.Div0.mul_div_le ka 2). destruct o;cbn [origin] in *;lia. }
 pose proof (window_both _ _ _ _ _ _ H (index_line o Q) W) as F.
 pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W) as Ch.
 pose proof (proj1 (Ch 1 ltac:(lia))) as A. replace (countO o Q+2*1) with u in A by (unfold u;lia).
 exact (shift_budgetO o n Fb Q s m Bs ts r Rt z L (conj Count (conj F (proj1 (Ch 2 ltac:(lia))))) A C G V Gap).
Qed.
End lin3h07_shift.

Module lin3e607_rise.
(* Both openings enter the same sequence of ascents at date zero. *)
Import Individual62 lin3r_rules lin3r_round lin3e221_loop lin3e224_rear lin3e494_front lin3e360_open lin3e223_place lin3e227_above lin3e227_start
 lin3e500_amount lin3e610_place lin3e20_asc lin3e20_zone lin3e368_origin lin3h05_origin.
Local Open Scope nat_scope.
Theorem first_stripe o n Fb y r R s m :
 let ka:=level n in let b:=indexO o 0 in let u:=countO o 0 in
 4+origin o<=ka -> carryData ka b u s m -> 3<=y ->
 savedRear y r=denZ (upperP ka) (zStart ka y) R ->
 exists dst, underToken (from_index (S n) Fb (b+8)) (stripe ka (b+6) (S (S u))) (bigToken s m) y r
   -[tm]->+ dst /\ freeAtO o n Fb R 0 (zStart ka y) dst.
Proof.
 intros ka b u K0 C Y Rear.
 assert (K:4<=ka) by lia.
 assert (D:2*(2+u)+5<=b /\ b+14<=12*ka) by (unfold b,u,indexO,countO;destruct o;cbn [origin];lia).
 pose proof (proj1 (amount_from_child ka b u s m K ltac:(lia) C)) as L.
 rewrite <-(saved_exact ka b u s m K ltac:(lia) C) in L.
 assert (GE:ge2 [bigToken s m]).
 { constructor;[|constructor]. clear - L. pose proof (lin3e111_conv.p4_pos (upperP ka)). lia. }
 destruct (shift_return_word o n Fb 0 s m [N.of_nat y;bigToken s m] [Tp] r
    R (zStart ka y) K0 (Nat.le_0_l _) C eq_refl
    ltac:(constructor;[lia|exact GE])) as (dst & Run & F).
 { fold ka. rewrite (proj2 (lin3e373_lift.token_front y _ 0inf _)),<-Rear.
   unfold savedRear. cbn [lin3e9_ret.gapsR]. reflexivity. }
 unfold returnPoint_word in Run. rewrite (proj1 (lin3e373_lift.token_front y _ _ _)) in Run.
 exists dst. exact (conj Run F).
Qed.
End lin3e607_rise.
