(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand e112_to_e216_room e115_to_e211_gate e121_to_e202_path e12_to_e12_place
 e137_to_e293_walk e15_to_e17_bval e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi r2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e368_origin.
Import lin3e36_res lin3e212_short lin3e115_entry lin3e16_res lin3e78_old lin3e137_cnt lin3e221_place lin3e221_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition origin (irr:bool) := if irr then 1 else 0.
Definition firstIndex (irr:bool) k := 2*k+origin irr.
Definition pairBase ka irr k := firstIndex irr k-2-i0K ka.
Definition restAt ka irr N k l :=
 resN l (map (lin3e78_old.chk ka) (seq (firstIndex irr k) (N-2*k))).
Definition slot n irr k t p l r c :=
 let ka:=level n in let N:=cntA (S n) irr in
 i0K ka+2<=firstIndex irr k /\ 2*k<=N /\
 pairState ka (pairBase ka irr k) t p (restAt ka irr N k l) r c.
Lemma index_step ka irr k : i0K ka+2<=firstIndex irr k ->
 i6K ka (pairBase ka irr k)=firstIndex irr k /\
 pairBase ka irr (S k)=pairBase ka irr k+2.
Proof. unfold i6K,pairBase,firstIndex. lia. Qed.
Lemma split_at ka irr N k l : i0K ka+2<=firstIndex irr k -> 2*S k<=N ->
 restAt ka irr N k l=two_more ka (pairBase ka irr k) (restAt ka irr N (S k) l).
Proof.
 intros I H. unfold restAt,two_more. rewrite (proj1 (index_step _ _ _ I)).
 replace (N-2*k) with (S (S (N-2*S k))) by lia.
 replace (firstIndex irr (S k)) with (S (S (firstIndex irr k))) by (unfold firstIndex;lia).
 reflexivity.
Qed.
Definition relayIndex irr k i := i+16=firstIndex irr k.
End lin3e368_origin.

Module lin3e259_block.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition pairsAt A Q := 8*A+4*Q.
Definition indexAt A Q := 2*pairsAt A Q-15.
Definition waitingAt A Q := 4*A+2*Q-6.
End lin3e259_block.

Module lin3e228_loop.
Import lin3r_rules lin3e36_res lin3e36_resK lin3e92_inv lin3e35_wok lin3e221_full lin3e221_next lin3e224_class lin3e228_capacity lin3e224_margin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition window ka i t j :=
 largeExp ka i t /\ 2<=j /\ margin ka (i+8*j) (t+2*j).
Lemma window_checks ka i t j : 3<=ka -> window ka i t j ->
 forall a, a<=j -> checkAt ka (i+8*a) (t+2*a).
Proof.
 intros K (E & J & B) a A.
 set (u:=i+8*a). set (v:=t+2*a).
 assert (D:largeExp ka u v) by (unfold largeExp,u,v in *;lia).
 assert (M:margin ka u v) by (unfold margin,smallIndex,u,v in *;lia).
 split;[|exact (conj M D)].
 assert (T:forall x y, 4*u+8*y<=4*x+8*v -> x<=u+6 -> y<=v+2 -> mergeOK ka x y).
 { intros x y L X Y. apply regular_index;[exact K| |].
   - unfold valOKh,hK. unfold largeExp in D. destruct (Nat.odd ka);lia.
   - unfold smallIndex. unfold margin,smallIndex in M. lia. }
 split;[apply T;lia|]. split;[apply T;lia|].
 split;[exact (proj1 (T (u+4) (S v) ltac:(lia) ltac:(lia) ltac:(lia)))|apply T;lia].
Qed.
End lin3e228_loop.

Module lin3e368_carry.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e212_merge lin3e212_short lin3e36_resK lin3e115_entry lin3e35_size lin3e220_merge
 lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_cross lin3e221_place lin3e221_full lin3e222_values lin3e222_pair.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem carry_at ka nn b t w g L r c :
 let i:=i6K ka b in let j:=2+t in
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 mergeOK ka i t -> childOK ka i j w -> (ccUK ka<=Z.of_nat g)%Z ->
 pairState ka b t (Placed w) (two_more ka b L) (olderGap ka g r) c ->
 (0<signedM ka i j w)%Z /\
 exists s m, childNumbers ka i j w s m /\
 c -[tm]->+ ascent ka L (blocks ka i t) s m g r.
Proof.
 intros i j K F Y (E & V & B) A G (X & W & ->).
 change (4100<=w) in W.
 set (R:=olderGap ka g r).
 pose proof (hl_K ka K) as H.
 destruct (cross_all ka nn b t L (trainS (PK ka) (N.of_nat w) R)
   (6*LpN (PK ka)) K F Y X E ltac:(clear - H;lia)) as (Z0 & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;lia).
 fold i j in Z0,S1,U,D,P.
 destruct (regular_merge ka i j L (blocks ka i t) w R _ _ K ltac:(unfold j;lia)
   V B W Z0 S1 U D) as (rho & m & M & T).
 destruct (frozen_carry ka i j w rho m g L (blocks ka i t) r K W M A G) as (O & s & x & C & Q).
 split;[exact O|]. exists s,x. split;[exact C|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ T Q)).
Qed.
End lin3e368_carry.

Module lin3e369_cycle.
Import lin3r_rules lin3e36_res lin3e212_short lin3e36_resK lin3e213_pair lin3e115_entry lin3e220_choice lin3e137_cnt lin3e222_child lin3e221_blocks
 lin3e221_place lin3e221_full lin3e221_loop lin3e222_values lin3e222_pair lin3e222_five lin3e223_cycle lin3e368_origin lin3e368_carry lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma unpack n irr k t p l r c :
 let ka:=level n in let N:=cntA (S n) irr in
 2*S k<=N -> slot n irr k t p l r c ->
 pairState ka (pairBase ka irr k) t p
 (two_more ka (pairBase ka irr k) (restAt ka irr N (S k) l)) r c.
Proof.
 intros ka N J (I & _ & H). rewrite <- (split_at _ _ _ _ _ I J). exact H.
Qed.
Lemma pack n irr k t p l r c :
 let ka:=level n in let N:=cntA (S n) irr in
 i0K ka+2<=firstIndex irr k -> 2*S k<=N ->
 pairState ka (pairBase ka irr k+2) t p (restAt ka irr N (S k) l) r c ->
 slot n irr (S k) t p l r c.
Proof.
 intros ka N I J H. unfold slot. fold ka. rewrite (proj2 (index_step _ _ _ I)).
 split;[unfold firstIndex in *;lia|exact (conj J H)].
Qed.
Theorem finish_at n irr k nn t W l r c z :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 i0K ka+2<=i -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 slot n irr (S k) (S t) (Placed W) l r c ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 (p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 (0<signedM ka (i+6) (S (S (2+t))) w)%Z /\
 exists s m, childNumbers ka (i+6) (S (S (2+t))) w s m /\
 c -[tm]->+ ascent ka (restAt ka irr N (fourMore k) l)
   (blocks ka (i+6) (S (S t))) s m g r.
Proof.
 intros ka N b i I J F Y (A & B & C & D) U R H g w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (next_test ka i t K A B C D) as T.
 destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
 destruct (pay_bound ka z g K U V) as (Pay & Bound).
 unfold fourMore in J.
 assert (L:forall h, k<=h -> i6K ka (pairBase ka irr h)=i+2*(h-k) /\
    pairBase ka irr h=b+2*(h-k) /\ i0K ka+2<=firstIndex irr h).
 { unfold b,pairBase,i6K,i,firstIndex in *;(clear - I b ka;lia). }
 destruct (L (S k) ltac:(lia)) as (L1 & Y1 & I1).
 destruct (L (S (S k)) ltac:(lia)) as (L2 & Y2 & I2).
 destruct (L (S (S (S k))) ltac:(lia)) as (L3 & Y3 & I3).
 replace (2*(S k-k)) with 2 in L1 by lia.
 replace (2*(S (S k)-k)) with 4 in L2 by (clear;lia).
 replace (2*(S (S (S k))-k)) with 6 in L3 by lia.
 pose proof (unpack n irr (S k) _ _ _ _ _ ltac:(fold N;lia) H) as H0.
 rewrite <-L1 in B,O.
 destruct (complete_merge ka nn (pairBase ka irr (S k)) (S t) _ _ _ _ K F ltac:(clear - Y Y1 b ka;lia) B O H0) as (_ & _ & x & P & State1).
 rewrite L1 in State1.
 pose proof (pack n irr (S k) _ _ l _ _ I1 ltac:(fold N;lia) State1) as S1.
 pose proof (unpack n irr (S (S k)) _ _ _ _ _ ltac:(fold N;lia) S1) as H1.
 rewrite <-L2 in C.
 destruct (placement ka nn (pairBase ka irr (S (S k))) (S t) _ _ _ _ K F ltac:(clear - Y Y2 b ka;lia) C H1) as (_ & y & Q & State2).
 rewrite L2 in State2. fold w in State2.
 pose proof (pack n irr (S (S k)) _ _ l _ _ I2 ltac:(fold N;lia) State2) as S2.
 pose proof (unpack n irr (S (S (S k))) _ _ _ _ _ J S2) as H2.
 rewrite <-L3 in D,T.
 destruct (carry_at ka nn (pairBase ka irr (S (S (S k)))) (S (S t)) w g _ r y K F ltac:(lia) D T Pay H2) as (Sign & s & m & Numbers & Path).
 rewrite L3 in Sign,Numbers,Path.
 split;[exact Bound|]. split;[exact Sign|]. exists s,m.
 exact (conj Numbers (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Path))).
Qed.
End lin3e369_cycle.

Module lin3e369_relay.
Import lin3r_rules lin3e36_res lin3e36_resK lin3e137_cnt lin3e222_child lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_eight lin3e224_rear
 lin3e227_relay lin3e368_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition RelayAt n irr k i t l r c :=
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k /\ 2*k<=cntA (S n) irr /\ relayIndex irr k i /\
 gates ka i t /\ gates ka j d /\
 exists s m u x, carryData ka i t s m /\ carryData ka j d u x /\
 c=ascent ka (restAt ka irr (cntA (S n) irr) k l) (blocks ka (j+6) (twoExtra d))
    u x (newGap ka j d s m) r.
End lin3e369_relay.

Module lin3e369_depth.
Import lin3r_rules lin3e228_loop lin3e224_margin lin3e221_next lin3e83_law lin3e36_res lin3e36_resK lin3e35_kap lin3e368_origin.
Local Open Scope nat_scope.
Lemma window_both ka irr k i t j :
 i0K ka+4<=firstIndex irr k -> relayIndex irr k i ->
 window ka i t j -> fitsK ka (pairBase ka irr k+10).
Proof.
 intros I H (_ & J & B). unfold fitsK,pairBase,PbK.
 unfold relayIndex in H. unfold margin,smallIndex,pK in B. lia.
Qed.
End lin3e369_depth.

Module lin3e374_dates.
Import lin3r_rules lin3e259_block lin3e227_relay lin3e368_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition pairsB irr A Q := pairsAt A Q+2*(1-origin irr).
Definition indexB irr A Q := indexAt A Q+3*(1-origin irr).
Definition waitB irr A Q := waitingAt A Q+(1-origin irr).
Definition remB ka irr A Q := balanceAt ka (indexB irr A Q) (waitB irr A Q).
Local Opaque balanceAt.
End lin3e374_dates.

Module lin3e227_place.
Import lin3e17_val lin3e35_cst lin3r_rules lin3r_round lin3w_episodes lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e36_resK
 lin3e115_entry lin3e216_room lin3e92_crossz lin3e83_law lin3e12_place lin3s3_ret lin3e92_inv lin3e89_climb lin3e9_unit lin3e9_inv lin3e221_blocks
 lin3e221_place lin3e223_place lin3e223_token lin3e221_cross lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem place_hidden ka nn b t X l r Ke W0 r0 :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0 = [S0]^^(N.to_nat (X-2)) *> r ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', lin3w_wipe.CHr (two_more ka b l)
  (Ke ++ btoks (blocks ka (i4K ka b) t)) W0 r0 -[tm]->+ c' /\
 pairState ka (b+2) (S t) (Placed w) l r c'.
Proof.
 intros K F J A E U HK HW R i w.
 destruct (lower_room _ _ _ _ K E U) as (X0 & W & G).
 pose proof (floor_out _ _ _ _ K F J E) as T.
 destruct (cross_hidden ka nn b t l r (X-2) Ke W0 r0 HK HW R K F J A E ltac:(lia))
    as (Y & S1 & B & D & P). fold i in Y,S1,B,D,P.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 destruct E as (H & _).
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia)) as V.
 fold z p in V. fold i in W,G. fold w in W,G.
 assert (Pl:placeB p s (X-2-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[exact K|exact S1|]. fold p.
   pose proof (KR_K ka K) as M. fold p in M. clear - D V M G X0. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (blocks ka i t))) r
    ltac:(unfold p,PK;lia) Pl) as Run.
 rewrite dts_train in Run by (unfold p,PK;lia).
 split;[exact W|]. exists (walking ka (b+2) (S t) (Placed w) l r).
 split.
 - eapply progress_trans;[exact P|].
   unfold walking. change (i4K ka (b+2)) with i. rewrite more_block.
   unfold walkS,trainS. fold p. rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
   replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
      by (clear - B V;lia). exact Run.
 - split;[exact T|]. split;[|reflexivity].
   change (4100<=w).
   pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
   change (4096<=p4 (upperP ka))%Z in O. clear - W O. lia.
Qed.
End lin3e227_place.

Module lin3e787_first.
(* Placing and lifting over any word Ke. *)
Import Individual62 lin3r_rules lin3d27_death lin3e115_entry lin3e137_cnt lin3e13_turn lin3e20_asc lin3e221_blocks lin3e221_full lin3e221_loop
 lin3e223_cycle lin3e223_place lin3e223_token lin3e224_rear lin3e227_place lin3e227_relay lin3e368_origin lin3e369_cycle lin3e36_res lin3e36_resK
 lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e221_place lin3e93_sweep lin3e20_zone lin3e213_pair lin3e369_relay.
Local Open Scope nat_scope.
Theorem place_word n irr k nn i t l r s m ts Ke out :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> enables ka j d -> carryData ka i t s m ->
 lin3w_wipe.startsPO' ts=true -> Forall (le 2) Ke ->
 rs (tl0 (lin3w_episodes.fw Ke ts)) r = [S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists mid,lin3w_wipe.CHr (ls left (btoks (blocks ka (i+6) d))) Ke ts r -[tm]->+ mid /\
 slot n irr (S k) (S d) (Placed w) l out mid.
Proof.
 intros ka b j d I L J F Y A T C V0 OK Side left w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (E1:i4K ka b=i+6) by (unfold i4K,b,pairBase;lia).
 assert (E2:i6K ka b=j) by (unfold i6K,b,pairBase,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) d).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=d) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,pairBase;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (i+6) by (unfold i6K,b,pairBase;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 set (N:=cntA (S n) irr) in *.
 assert (M:enables ka (i6K ka b) d) by (rewrite E2;exact T).
 destruct (place_hidden ka nn b d _ (restAt ka irr N (S k) l) out _ ts r K F ltac:(lia) E3 M U OK V0 Side)
    as (V & mid & Q & State).
 rewrite E1 in Q. rewrite E2 in V,State.
 assert (I0:i0K ka+2<=firstIndex irr k) by lia.
 assert (J0:2*S k<=N) by (unfold fourMore in J;lia).
 pose proof (pack n irr k _ _ l _ _ I0 J0 State) as Inv.
 split;[exact V|]. exists mid. split;[|exact Inv].
 unfold left. fold ka N. rewrite (split_at _ _ _ _ _ I0 J0).
 rewrite lin3d27_death.CHr_ls. exact Q.
Qed.
Theorem lift_word n irr k nn i t l r s m ts Ke out :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> gates ka j d -> carryData ka i t s m ->
 lin3w_wipe.startsPO' ts=true -> Forall (le 2) Ke ->
 rs (tl0 (lin3w_episodes.fw Ke ts)) r = [S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 exists dst, lin3w_wipe.CHr (ls left (btoks (blocks ka (i+6) d))) Ke ts r -[tm]->+ dst /\
 RelayAt n irr (fourMore k) i t l out dst.
Proof.
 intros ka b j d I L J F Y A T C V0 OK Side left.
 destruct (place_word n irr k nn i t l r s m ts Ke out I L J F Y A (proj1 (proj1 T)) C V0 OK Side) as (V & mid & Q & Inv).
 fold ka j d left in V,Q,Inv.
 assert (Size:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 assert (E:j=firstIndex irr k) by exact L.
 pose proof T as T0. rewrite E in T0.
 destruct (finish_at n irr k nn d _ l _ mid (upperP ka) ltac:(fold ka;lia) J F Y T0 Size V Inv)
   as (_ & _ & u & x & C' & Run).
 fold ka in C',Run. rewrite <-E in C',Run.
 eexists. split;[exact (progress_trans _ _ _ _ Q Run)|].
 unfold RelayAt. cbv zeta. fold ka j d.
 split;[unfold fourMore,firstIndex in *;lia|]. split;[exact J|].
 split;[unfold relayIndex,fourMore,firstIndex in *;lia|].
 split;[exact A|]. split;[exact T|]. exists s,m,u,x. exact (conj C (conj C' eq_refl)).
Qed.
Theorem place_first n irr k nn i t l r s m ts Bs out :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> enables ka j d -> carryData ka i t s m ->
 lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r) = [S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists mid,lin3w_wipe.CHr (ls (ls left (btoks (blocks ka (i+6) d))) (btoks Bs)) [] ts r -[tm]->+ mid /\
 slot n irr (S k) (S d) (Placed w) l out mid.
Proof.
 intros ka b j d I L J F Y A T C V0 GE Gap left w. rewrite lin3d27_death.CHr_ls,app_nil_l.
 apply (place_word n irr k nn i t l r s m ts _ out I L J F Y A T C V0 (btoks_ge2 Bs GE)).
 rewrite (walk_blocks Bs ts r V0 GE). exact Gap.
Qed.
End lin3e787_first.

Module lin3e373_lift.
Import lin3c3_marker lin3d27_death lin3e9_inv lin3e227_relay lin3e223_cycle lin3e223_place lin3e221_loop lin3e137_cnt lin3e369_relay lin3e368_origin
 lin3e221_blocks lin3e20_asc lin3e13_turn lin3e9_ret lin3e36_resK lin3e36_res lin3e224_rear lin3r_round lin3r_rules lin3e787_first.
Local Open Scope nat_scope.
Lemma token_front v Bs l r :
 lin3w_wipe.CHr (ls l (btoks (N.of_nat v::Bs))) [] [Tp] r=lin3w_wipe.CHr (ls l (btoks Bs)) [2;v] [Tp] r /\
 gapsR (N.of_nat v::Bs) (rs (tl0 [Tp]) r)=gapsR Bs ([S0]^^(v-2) *> mk6 *> r).
Proof.
 unfold lin3w_wipe.CHr. cbn [btoks flat_map app gapsR tl0 rs]. rewrite Nat2N.id.
 replace (N.to_nat (N.of_nat v-2)) with (v-2) by lia. split;reflexivity.
Qed.
Theorem lift_saved_word n irr k nn i t l r s m ts Bs out :
 let ka:=level n in let b:=pairBase ka irr k in
 let j:=nextEight i in let d:=twoExtra t in
 i0K ka+4<=firstIndex irr k -> i+8=firstIndex irr k ->
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> gates ka j d -> carryData ka i t s m ->
 lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r) = [S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 let left:=restAt ka irr (cntA (S n) irr) k l in
 exists dst, lin3w_wipe.CHr (ls (ls left (btoks (blocks ka (i+6) d))) (btoks Bs)) [] ts r -[tm]->+ dst /\
 RelayAt n irr (fourMore k) i t l out dst.
Proof.
 intros ka b j d I L J F Y A T C V0 GE Gap left. rewrite lin3d27_death.CHr_ls,app_nil_l.
 apply (lift_word n irr k nn i t l r s m ts _ out I L J F Y A T C V0 (btoks_ge2 Bs GE)).
 rewrite (walk_blocks Bs ts r V0 GE). exact Gap.
Qed.
End lin3e373_lift.
