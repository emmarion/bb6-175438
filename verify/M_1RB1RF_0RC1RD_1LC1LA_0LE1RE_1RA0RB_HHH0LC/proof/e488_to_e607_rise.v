(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e111_conv_to_int e112_to_e216_room e121_to_e202_path e137_to_e293_walk e197_to_e356_size
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin
 e360_to_e496_extra e37_to_e127_toti e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e508_to_e510_size
 e74_to_e96_ind e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e514_gate.
Import lin3e35_kap lin3e508_dist lin3e83_law lin3e92_crossz lin3e481_width lin3e531_accept lin3e510_cert lin3e508_size lin3e93_sweep
 lin3e510_spans lin3e510_size lin3e493_match lin3e28_cert lin3e9_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma first_fit ka m f : 4<=ka /\ 5<=m<=2*ka+6 -> smallFactor m f ->
 contactFit 7 3 275 1600 ka (Nat.min (m+4) (ka+3)) (widthR m) f.
Proof.
 intros K (F & [v D] & L & A & _ & B). set (t:=Nat.min (m+4) (ka+3)).
 split;[unfold widthR;lia|]. split.
 - destruct (le_lt_dec 8 t) as [H|H].
   + right. assert (M:(240*Z.of_nat (widthR (2*t))<=p4 t)%Z).
     { clear - H. unfold widthR. induction H;[change (p4 8) with 65536%Z;lia|rewrite quad_step;lia]. }
     unfold widthR in *. lia.
   + left. change (p4 7) with 16384%Z. unfold widthR. lia.
 - split;[exact F|]. split;[|unfold smallA,smallB in *;lia].
   exists (v*p4 (m+4-t))%Z. rewrite D at 1. replace (m+4) with (t+(m+4-t)) at 1 by lia. rewrite quad_plus. ring.
Qed.
(* The first contact and every subsequent stripe have the same two coefficients. *)
Theorem factor_window ka m f X :
 4<=ka /\ 5<=m<=2*ka+6 -> smallFactor m f -> (0<=X)%Z ->
 let h:=ka+widthR m-1 in
 (2*S h<=P0K ka -> exists z,(15*X=smallA f+p4 ka*smallB f+p4 (S h)*z)%Z) ->
 winC (child_size ka) (ka+4) h 0 (Z.to_N X mod 4^N.of_nat (S h))=true.
Proof.
 intros K J X0 h Digits.
 pose proof (size_eq ka ltac:(lia)) as Size.
 assert (Pay:(60*Z.of_nat (child_size ka)+105<=p4 ka*smallB f)%Z).
 { destruct J as (_ & _ & _ & _ & D & _). pose proof (quad_pos ka). nia. }
 pose proof (proj2 (min_width ka (ka+4) ltac:(lia)) ltac:(lia)) as Q.
 apply N2Z.inj_le in Q. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z in Q.
 destruct (two_words ka _ _ _ 7 3 275 1600 3 (child_size ka) (ka+4)
   eq_refl ltac:(lia) (first_fit ka m f K J) ltac:(unfold child_size,PK,widthR;lia) Q Pay)
   as (y & E & C & (H & D) & (G & L & U) & Low & F & A).
 fold (smallA f) (smallB f) in E. fold h in C,H,D,U,F,A.
 destruct (Digits ltac:(clear - C;lia)) as [z Z].
 assert (Y:(X mod mZ h=Z.of_N y mod mZ h)%Z).
 { apply (cancel15 _ _ _ (-z)%Z). rewrite (p4_eq (S h)) in Z. unfold mZ. clear - E Z. lia. }
 rewrite (mod_price _ _ h X0 Y ltac:(clear - U;lia)).
 apply by_prices;try assumption;try (unfold h,widthR in *;clear - K H D;lia);try (clear - L;lia).
 rewrite <-(N.add_0_r y). exact (proj1 (Low 4 0%N ltac:(lia))).
Qed.
End lin3e514_gate.

Module lin3e492_up.
Import lin3r_rules lin3e35_kap lin3e213_pair lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child
 lin3e222_values lin3e703_bound lin3e492_band lin3e37_lean lin3e514_gate lin3e510_size lin3e508_size lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem tested_ascent ka i j w rho m g l Xs r :
 (4<=ka)%nat -> (1<=j<=i-2*j)%nat -> (2<=i-2*j<=2*ka+6)%nat -> (i+6<=12*ka)%nat ->
 (4100<=w)%nat -> paidM ka (i+6) (S (S j)) rho m ->
 Z.of_nat w=cycleGap ka i j -> ccUK ka<=Z.of_nat g ->
 let y:=childTest ka (i+6) (S (S j)) w in
 (0<signedM ka (i+6) (S (S j)) w /\ 0<y /\ 4*y<=p4 (sizeM ka)) /\
 exists s n, childNumbers ka (i+6) (S (S j)) w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K J D I W M A G. assert (H:(3<=ka)%nat) by lia.
 assert (E:expOK i j) by (unfold expOK;lia). set (u:=(i-2*j)%nat).
 destruct (narrow_test ka i j w K (proj1 J) E I A) as [L U].
 pose proof (a_ge ka H).
 set (h:=Nat.max 5 u).
 destruct (carry_checked ka (i+6) (S (S j)) w rho m g l Xs r (ka+4) (ka+widthR h-1) 0
    H W M ltac:(lia) ltac:(lia)) as [P Move];[|exact G|].
 - apply (factor_window ka h _ (childTest ka (i+6) (S (S j)) w) ltac:(unfold h,u;lia) (room_a u j J (proj1 D)) ltac:(lia)).
   intros R. destruct (cycle_digits ka i j w _ H R (proj1 J) ltac:(unfold expOK in *;lia) A) as [z Z].
   exists z. rewrite Z,(splitY ka (i+2) u (S j) ltac:(lia) ltac:(unfold u;lia)).
   unfold smallA,smallB. ring.
 - split;[|exact Move]. rewrite (proj2 (width_eq ka)),p4_eq. lia.
Qed.
End lin3e492_up.

Module lin3e525_bridge.
Import lin3r_rules lin3e96_ind lin3e221_blocks lin3e223_eight lin3e224_rear lin3e360_open lin3e494_front lin3e223_return lin3e137_cnt
 lin3e223_cycle lin3e227_relay lin3e368_origin lin3e224_class lin3e221_next lin3e221_loop lin3e369_depth lin3e228_loop lin3e224_margin lin3e36_res
 lin3e36_resK lin3e92_crossz lin3h05_origin.
Local Open Scope nat_scope.
Notation freeAt := lin3h05_origin.freeAt.
(* At the first date both gates fit even at the regular opening Q=0, level 4. *)
Lemma date_gatesO o n Q :
 let ka:=level n in 4+Q<=ka -> first_dateO o ka<=Q ->
 let i:=indexO o Q in let t:=countO o Q in
 gates ka i t /\ gates ka (nextEight i) (twoExtra t).
Proof.
 intros ka K D i t. apply correct_dateO in D.
 assert (B:window ka i t 2).
 { pose proof (pK_big ka ltac:(lia)).
   pose proof (pK_l ka). pose proof (lin3e36_res.lZ ka ltac:(lia)).
   unfold window,largeExp,margin,smallIndex,i,t,indexO,countO. destruct o;cbn [origin] in *;lia. }
 pose proof (window_checks ka i t 2 ltac:(lia) B) as C.
 split.
 - pose proof (proj1 (C 0 ltac:(lia))) as A. rewrite !Nat.add_0_r in A. exact A.
 - replace (twoExtra t) with (t+2*1) by (unfold twoExtra;lia). exact (proj1 (C 1 ltac:(lia))).
Qed.
(* The left tape is indexed identically on both sides of the first
   date. The origin correction cancels from the remaining length. *)
Lemma same_leftO o n Q :
 from_index (S n) (indexO o Q+16)=restAt (level n) o (cntA (S n) o) (pairsO o Q) (Lres (S n)).
Proof.
 unfold from_index,restAt. rewrite (index_line o Q).
 unfold firstIndex. replace (cntA (S n) false-(2*pairsO o Q+origin o)) with (cntA (S n) o-2*pairsO o Q)
   by (unfold cntA;destruct o,(Nat.even (S n));cbn [origin];lia). reflexivity.
Qed.
End lin3e525_bridge.

Module lin3e526_path.
Import lin3e502_date lin3e221_loop lin3e137_cnt lin3e96_ind lin3e221_blocks lin3e223_eight lin3e360_open lin3e230_enter lin3e494_front lin3e497_balance
 lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone lin3e223_place lin3e227_relay lin3e368_origin lin3e224_rear lin3e222_child lin3h05_origin
 lin3e525_bridge.
Local Open Scope nat_scope.
Local Opaque btoks afterChild newGap.
Definition freeLeftO o n Q :=
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 let b:=i+8+6 in let a:=S (S (S (S t))) in
 ls (restAt ka o (cntA (S n) o) (pairsO o Q) (Lres (S n))) (btoks (blocks ka b a)).
Lemma open_upO o n R Q z c :
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 freeAtO o n R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeftO o n Q) u x Y (denZ (upperP ka) z R).
Proof.
 intros ka i t (_ & G & s & m & u & x & A & C & ->). fold ka i t in G,A,C |- *.
 assert (K:4<=ka) by (unfold ka,level;lia).
 set (g:=newGap ka (nextEight i) (twoExtra t) s m).
 assert (D:(Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) u)=balanceAt ka i t)%Z).
 { destruct (le_dec (first_dateO o ka) Q) as [L|E].
   - destruct (G L) as [H J]. exact (relay_guard ka i t s m u x ltac:(lia) H (proj2 (proj1 (proj2 J))) A C).
   - rewrite correct_dateO in E.
     assert (J:2*(2+t)+5<=i /\ i+14<=12*ka).
     { clear - E K. unfold i,t,indexO,countO. destruct o;cbn [origin] in *;lia. }
     exact (relay_balance ka i t s m u x K J A C). }
 pose proof (proj1 C) as T. rewrite upperSize in D,T.
 exists u,x,(N.of_nat (afterChild ka g)).
 refine (conj C (conj T (conj _ _))).
 - lia.
 - unfold ascent,upAt,freeLeftO. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
Definition freeLeft := freeLeftO false.
Lemma free_up n R Q z c :
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 freeAt n R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeft n Q) u x Y (denZ (upperP ka) z R).
Proof. exact (open_upO false n R Q z c). Qed.
End lin3e526_path.

Module lin3e610_place.
Import lin3r_rules lin3d27_death lin3e13_turn lin3e20_asc lin3e223_place lin3e223_token lin3e486_front lin3e494_front lin3e221_cross lin3e227_place
 lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_loop lin3e222_pair lin3e224_rear lin3e360_open
 lin3e497_balance lin3e223_eight lin3e492_up lin3e92_inv lin3e93_sweep lin3e525_bridge lin3h05_origin lin3e368_origin
 lin3e369_cycle lin3e486_align lin3e223_cycle lin3e222_values lin3e220_merge lin3e222_child.
Local Open Scope nat_scope.
Lemma place_returned_word ka b t X l r ts Bs out :
 4<=ka -> open_at ka (b+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (X-2)) *> out ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 lin3w_wipe.CHr (ls (ls (two_in ka b l) (btoks (stripe ka b t))) (btoks Bs))
      [] ts r -[tm]->+ placed ka i (S t) l w out.
Proof.
 intros K F U V GE Gap i w.
 pose proof (btoks_ge2 Bs GE) as OK.
 pose proof (walk_blocks Bs ts r V GE) as Side. rewrite Gap in Side.
 destruct (place_under ka b t X l out _ ts r K F U OK V Side) as (T & P).
 split;[exact T|]. rewrite !lin3d27_death.CHr_ls. exact P.
Qed.
Definition returnPoint_word n b u Bs ts r :=
 lin3w_wipe.CHr
   (ls (ls (from_index (S n) (b+8)) (btoks (stripe (level n) (b+6) (S (S u))))) (btoks Bs))
   [] ts r.
(* Index by the destination date Q. The opening and later shifts use
   the same four pairs. Only the price and the child window differ. *)
Theorem shift_return_word o n Q s m Bs ts r R z :
 let ka:=level n in let b:=indexO o Q in let u:=countO o Q in
 let j:=b+8 in let e:=S (S u) in let out:=denZ (upperP ka) z R in
 ((4+origin o<=ka /\ Q<=first_dateO o ka) \/
  (2*pairsO o Q<=cntA (S n) o /\ fits_at ka (j+6) /\ gates ka b u /\ gates ka j e)) ->
 carryData ka b u s m -> lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 exists dst, returnPoint_word n b u Bs ts r -[tm]->+ dst /\ freeAtO o n R Q z dst.
Proof.
 intros ka b u j e out Date C V GE Gap.
 assert (K:4<=ka) by (unfold ka,level;lia).
 assert (O:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (I:2*(2+u)+5<=b) by (unfold b,u,countO,indexO;lia).
 assert (Tr:3*(2+e)+1<=j) by (unfold j,e,b,u,indexO,countO;lia).
 assert (Range:(b+14<=12*ka /\ 4+2*Q<=ka) \/
   (2*pairsO o Q<=cntA (S n) o /\ fits_at ka (j+6) /\ gates ka b u /\ gates ka j e)).
 { destruct Date as [(A & D)|Late];[left|exact (or_intror Late)].
   unfold first_dateO in D. pose proof (Nat.Div0.mul_div_le (2*origin o+(ka-12)) 8).
   unfold b,indexO. lia. }
 assert (Count:b+16<=cntA (S n) false).
 { destruct Range as [(J & _)|(J & _)].
   - pose proof (kL_ge (S n)). unfold cntA,ka,level in *. destruct (Nat.even (S n));lia.
   - unfold b,indexO,pairsO,cntA in *. destruct o,(Nat.even (S n));cbn [origin] in *;lia. }
 assert (Plan:(3*p4 (upperP ka)<=Z.of_N (bigToken s m))%Z /\ open_at ka j e /\
    merge_at ka (j+2) (S e) /\ open_at ka (j+4) (S e) /\ merge_at ka (j+6) (S (S e))).
 { destruct Range as [(J & _)|(_ & F & A & (B & D & E & T))].
   - split;[exact (direct_token ka b u s m K ltac:(lia) C)|].
     unfold j in *. fold e in Tr.
     split;[exact (proj1 (early_merge ka (b+8) e K ltac:(lia) ltac:(lia)))|].
     split;[apply early_merge;lia|]. split;[|apply early_merge;lia].
     exact (proj1 (early_merge ka (b+8+4) (S e) K ltac:(lia) ltac:(lia))).
   - split;[exact (carry_token ka b u s m ltac:(lia) A C)|].
     split;[apply late_cross;[unfold fits_at in *;lia|exact (proj1 B)]|].
     split;[apply late_merge;[unfold fits_at in *;lia|exact D]|].
     split;[apply late_cross;[unfold fits_at in *;lia|exact E]|exact (late_merge _ _ _ F T)]. }
 destruct Plan as (A & Open & M1 & Next & M2).
 set (l:=from_index (S n) (b+16)).
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 replace j with (b+6+2) in Open by (unfold j;lia).
 destruct (place_returned_word ka (b+6) e (bigToken s m) L r ts Bs out K Open A V GE Gap) as (F & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (three_pairs ka j (S e) (lowerGap ka j e (bigToken s m)) l out (upperP ka) K M1 Next M2 Z F)
   as ((W & G) & (B & _) & rho & a & Pay & Run).
 set (f:=newGap ka j e s m). set (X:=stripe ka (j+6) (S (S e))).
 assert (End:exists v x,carryData ka j e v x /\
   mergedM ka l X (produced ka j e) (olderGap ka f out) rho a -[tm]->+ ascent ka l X v x f out).
 { destruct Range as [(J & D)|(_ & _ & _ & (T & _ & _ & H))].
   - exact (proj2 (tested_ascent ka j (2+e) (produced ka j e) rho a f l X out K
       ltac:(clear - Tr;lia) ltac:(unfold j,e,b,u,indexO,countO;lia) ltac:(unfold j;lia) W Pay G B)).
   - exact (proj2 (frozen_carry ka (j+6) (S (S (2+e))) (produced ka j e) rho a f l X out
       ltac:(lia) W Pay (next_test ka j e ltac:(lia) T H) B)). }
 destruct End as (v & x & C' & Last). eexists. split.
 - unfold returnPoint_word. replace (b+8) with (b+6+2) by lia.
   do 4 (rewrite from_pair by lia).
   replace (b+6+2) with j by (unfold j;lia).
   replace (j+2+2) with (j+4) by lia. replace (j+4+2+2) with (b+16) by (unfold j;lia).
   exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run Last)).
 - split.
   + unfold b,indexO,cntA in Count. unfold pairsO,cntA.
     destruct o,(Nat.even (S n));cbn [origin] in *;lia.
   + split.
     * intros D. destruct Range as [(_ & T)|(_ & _ & P)];[exact (date_gatesO o n Q ltac:(fold ka;lia) D)|exact P].
     * exists s,m,v,x. refine (conj C (conj C' _)). rewrite <- (same_leftO o n Q). reflexivity.
Qed.
End lin3e610_place.

Module lin3h07_shift.
Import lin3e36_resK lin3e137_cnt lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe
 lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3h05_origin lin3e228_loop lin3e369_depth lin3e526_path
 lin3e221_blocks lin3e221_place lin3e223_token lin3e369_cycle lin3e221_cross lin3e610_place lin3e216_room lin3e486_align lin3e13_turn lin3e93_sweep lin3e213_pair.
Local Open Scope nat_scope.
Lemma shift_index o ka Q : first_dateO o ka<=Q -> i0K ka+4<=firstIndex o (pairsO o Q).
Proof.
 intro L. apply correct_dateO in L. unfold firstIndex,pairsO,i0K.
 pose proof (Nat.Div0.mul_div_le ka 2). destruct o;cbn [origin] in *;lia.
Qed.
Lemma shift_pair o Q : firstIndex o (pairsO o Q)=nextEight (indexO o Q+8).
Proof. pose proof (index_line o Q) as E. unfold relayIndex in E. unfold nextEight. lia. Qed.
(* The first placement is independent of how many of the next
   crossings succeed. Keep the saved gaps Bs and the suffix out. *)
Theorem shift_placeO o n Q s m Bs ts r out :
 let ka:=level n in let k:=pairsO o Q in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 let j:=nextEight b in let d:=twoExtra u in
 2*fourMore k<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 gates ka b u -> enables ka j d -> carryData ka b u s m ->
 ge2 Bs -> startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\ exists mid,
 CHr (ls (freeLeftO o n Q) (btoks Bs)) [] ts r -[tm]->+ mid /\
 placed_slot n o (S k) (S d) w (Lres (S n)) out mid.
Proof.
 intros ka k b u j d Count F A En C G V Gap w.
 assert (K:4<=ka) by (unfold ka,level;lia).
 pose proof (shift_pair o Q) as E. fold k b j in E.
 pose proof (carry_token ka b u s m ltac:(lia) A C) as U.
 pose proof (late_cross ka j d (fits_cycle ka o k _ F (le_n _) j ltac:(lia)) En) as Test.
 assert (J:b+6+2=j) by (unfold j,nextEight;lia). rewrite <-J in Test.
 set (N:=cntA (S n) o) in *.
 destruct (place_returned_word ka (b+6) d (bigToken s m) (restAt ka o N (S k) (Lres (S n)))
   r ts Bs out K Test U V G Gap) as (Bound & Run). rewrite J in Bound,Run. fold w in Bound,Run.
 split;[exact Bound|]. eexists. split.
 - unfold freeLeftO. fold ka N k. rewrite (split_at ka o N k (b+6) _ ltac:(lia) ltac:(unfold fourMore in Count;lia)).
   exact Run.
 - unfold placed_slot,slot. rewrite slot_index,E. exact (conj (proj2 En) eq_refl).
Qed.
Definition budgetO (o:bool) n Q :=
 let ka:=level n in
 2*pairsO o (S Q)<=cntA (S n) o /\
 fitsK ka (pairBase ka o (pairsO o Q)+10) /\
 gates ka (indexO o Q+8*2) (countO o Q+2*2).
Theorem shift_budgetO o n Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 ((4+origin o<=ka /\ S Q<=first_dateO o ka) \/ (budgetO o n Q /\ gates ka b u)) ->
 carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Rt (S Q) z dst.
Proof.
 intros ka b u Date C G V Gap.
 destruct (next_date o Q) as (_ & Ni & Nt).
 pose proof (shift_return_word o n (S Q) s m Bs ts r Rt z) as M. cbv zeta in M. rewrite Ni,Nt in M.
 unfold freeLeftO. rewrite <- (lin3e525_bridge.same_leftO o n Q).
 replace (indexO o Q+16) with (b+8) by (unfold b;lia).
 refine (M _ C V G Gap). destruct Date as [Early|((Count & F & B) & A)];[left;exact Early|right].
 pose proof (shift_pair o Q) as E. fold b in E.
 pose proof (fits_cycle ka o (pairsO o Q) _ F (le_n _) (b+8+6) ltac:(unfold nextEight in E;lia)) as Fit.
 replace (indexO o Q+8*2) with (b+8) in B by (unfold b;lia).
 replace (countO o Q+2*2) with (S (S u)) in B by (unfold u;lia).
 exact (conj Count (conj Fit (conj A B))).
Qed.
End lin3h07_shift.

Module lin3e607_rise.
(* Both openings enter the same sequence of ascents at date zero. *)
Import Individual62 lin3r_rules lin3r_round lin3e221_loop lin3e224_rear lin3e494_front lin3e360_open lin3e223_place lin3e227_above lin3e227_start
 lin3e497_balance lin3e610_place lin3e20_asc lin3e20_zone lin3e368_origin lin3h05_origin.
Local Open Scope nat_scope.
Theorem first_stripe o n y r R s m :
 let ka:=level n in let b:=indexO o 0 in let u:=countO o 0 in
 4+origin o<=ka -> carryData ka b u s m -> 3<=y ->
 savedRear y r=denZ (upperP ka) (zStart ka y) R ->
 exists dst, underToken (from_index (S n) (b+8)) (stripe ka (b+6) (S (S u))) (bigToken s m) y r
   -[tm]->+ dst /\ freeAtO o n R 0 (zStart ka y) dst.
Proof.
 intros ka b u K0 C Y Rear.
 assert (K:4<=ka) by lia.
 assert (D:2*(2+u)+5<=b /\ b+14<=12*ka) by (unfold b,u,indexO,countO;destruct o;cbn [origin];lia).
 pose proof (direct_token ka b u s m K ltac:(lia) C) as L.
 assert (GE:ge2 [bigToken s m]).
 { constructor;[|constructor]. clear - L. pose proof (lin3e111_conv.p4_pos (upperP ka)). lia. }
 destruct (shift_return_word o n 0 s m [N.of_nat y;bigToken s m] [Tp] r
    R (zStart ka y) (or_introl (conj K0 (Nat.le_0_l _))) C eq_refl
    ltac:(constructor;[lia|exact GE])) as (dst & Run & F).
 { fold ka. rewrite (proj2 (lin3e373_lift.token_front y _ 0inf _)),<-Rear.
   unfold savedRear. cbn [lin3e9_ret.gapsR]. reflexivity. }
 unfold returnPoint_word in Run. rewrite (proj1 (lin3e373_lift.token_front y _ _ _)) in Run.
 exists dst. exact (conj Run F).
Qed.
End lin3e607_rise.
