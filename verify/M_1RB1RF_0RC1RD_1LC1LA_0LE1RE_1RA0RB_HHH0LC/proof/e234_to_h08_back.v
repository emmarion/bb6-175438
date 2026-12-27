(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_z09_cross c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi e106_to_e194_cut
 e115_to_e362_gate e116_to_e208_marker e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e213_to_e220_choice
 e213_to_e221_partial e227_to_e335_child e229_to_e233_mark e229_to_e549_four e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall
 e30_to_e40_chk e35_to_e36_word e35_to_e702_cancel e36_to_e78_old e38_to_e579_speed e39_to_e365_tight e40_to_e108_tow e51_to_e111_item e51_to_e93_frz
 e77_to_perf_ta e84_to_zq_form e89_to_e701_range e93_to_e612_life e98_to_e240_wake m1_to_m2_reent.
From L3 Require lin3e449_band.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e234_fall.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3r19_jump lin3e190_merge lin3e213_contact lin3e9_inv
 lin3m2_ahalf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition overflow3 l Bs q a g r :=
 ls l (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv q *> [S0]^^g *> r.
Lemma even_fall q s m h V B :
 (s<=maxSN (evenF q))%N ->
 offset (evenF q) s h=(V+lin3e190_merge.bias [] q tE)%Z ->
 mass (evenF q) s m h=B ->
 (V+Z.of_nat (cOv q)<=base q)%Z ->
 let g:=Z.to_nat (base q-V-Z.of_nat (cOv q)) in
 let a:=N.of_nat (5+3*N.to_nat s+m) in
 (Z.of_N a=5+Z.of_nat B+V+lin3e190_merge.bias [] q tE)%Z /\ (2<=a)%N /\
 forall l Bs r, scene (evenF q) s (ls l (btoks Bs)) m h r -[tm]->+
 overflow3 l Bs q a g r.
Proof.
 intros T D M H g a.
 split.
 - unfold offset,psi in D. unfold mass in M. unfold a. lia.
 - split;[unfold a;lia|].
 intros l Bs r.
 assert (J:N.to_nat s<Lp q).
 { change (s<=LpN q-1)%N in T. pose proof (LpN_pos q). rewrite LpN_eq in *. lia. }
 pose proof (bc_ovf_x q (N.to_nat s) l (btoks Bs) m g r J) as R.
 pose proof (usedFN_eq (FE q tE) (N.to_nat s) (N.to_nat s)) as E. rewrite N2Nat.id in E.
 pose proof (used_psi (evenF q) s s (or_introl eq_refl) T (N.le_refl _)) as U.
 rewrite N.sub_diag in U.
 replace (usedF (FE q tE) (N.to_nat s) (N.to_nat s)+cOv q+g) with h in R
   by (unfold g,base,offset,evenF in *;lia).
 pose proof (phiFN_eq (FE q tE) (N.to_nat s)) as F. rewrite N2Nat.id in F.
 unfold scene,evenF. rewrite F. cbn [phiF fst snd].
 eapply progress_evstep_trans;[exact R|].
 unfold overflow3,lin3w_wipe.CHr.
 rewrite <- (app_nil_r (repeat Tp _)),rs_repP. cbn [rs].
 replace (N.to_nat a) with (S (S (3+(3*N.to_nat s+m)))) by (unfold a;lia).
 apply evstep_refl.
Qed.
End lin3e234_fall.

Module lin3e235_gaps.
Import lin3b2_rle lin3e20_zone lin3e9_unit lin3e9_inv lin3e223_place lin3e34_tr lin3e227_upper lin3e38_up lin3e9_ret lin3e30_lv2 lin3e11_inv
 lin3e230_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition refresh ka d rs a : lst :=
 (removelast (newLv (KR (upperP ka)) d rs),(a-2)%N,None,None).
Lemma gaps_reset ka d rs u x Bs a Rt :
 labelsU ka d rs u x Bs ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rt 0inf)=
 [S0]^^(N.to_nat (bigToken u x-2)) *>
 denZ (upperP ka) (zone ka (refresh ka d rs a)) Rt.
Proof.
 intros E. unfold labelsU in E. cbv zeta in E.
 set (P:=upperP ka) in *.
 set (ys:=removelast (newLv (KR P) d rs)) in *.
 assert (J:map Z.of_N (rev Bs)++[Z.of_N a]=Z.of_N (bigToken u x)::
   (map (fun v=>(KR P+6-3*v)%Z) ys++[Z.of_N a])) by (rewrite E;reflexivity).
 destruct (newGs_vals Bs a _ _ J) as (A & B).
 apply N2Z.inj in A.
 rewrite gapsR_new,A,B,map_app,map_map. cbn [map].
 assert (D:map (fun v=>Z.to_N (KR P+6-3*v-2)) ys=gapsOf P ys).
 { unfold gapsOf. apply map_ext. intro v. f_equal. lia. }
 rewrite D. replace (Z.to_N (Z.of_N a-2)) with (a-2)%N by lia.
 change ([S0]^^(N.to_nat (bigToken u x-2)) *> trailR (gapsOf P ys++[(a-2)%N]) (den Rt 0inf)=
    [S0]^^(N.to_nat (bigToken u x-2)) *> denZ P [(gapsOf P ys++[(a-2)%N],None,None)] Rt).
 rewrite denZ_cons. reflexivity.
Qed.
End lin3e235_gaps.

Module lin3e235_refresh.
Import lin3e223_place lin3e223_cycle lin3e38_fin lin3e34_tr lin3e27_inv lin3e227_relay lin3e228_capacity lin3e38_up lin3e228_free lin3e229_facts
 lin3e11_inv lin3e235_gaps.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem refresh_ok ka i t st a :
 let d:=balanceAt ka i t in
 let st':=refresh ka d (rsOf st) a in
 (3<=ka)%nat -> gates ka i t -> checkAt ka (nextEight i) (twoExtra t) ->
 Aligned ka i t st -> fits ka d st ->
 B0of (upperP ka) (M2K ka)<=Z.of_N (a-2) ->
 Aligned ka (nextEight i) (twoExtra t) st' /\
 length (rsOf st')=length (rsOf st) /\ hasSpace st'.
Proof.
 intros d st' K G C [[T _] H] F B.
 pose proof (lvk2_K ka K) as A. fold (upperP ka) in A.
 pose proof (lin3e40_lvg.crossG_core lin3e15_inst.ucfz _ _ _ _ _ _ _ _ _ _ (lin3e40_lvg.LvK_LvG _ _ _ _ _ _ _ _ _ _ A) (rsOf st) d 4096%N T H
   (capSb_ok _ _ _ _ _ F) (N.le_refl _)) as P.
 cbv zeta in P. rewrite <- (newLv_eq _ _ eq_refl) in P.
 destruct P as (_ & V & L & _ & _ & _ & _ & _ & _ & tl & E).
 split.
 - apply (align_next _ _ _ _ K G C).
   + split;[|exact B]. unfold st',refresh. cbn [fst].
     rewrite removelast_firstn_len. apply TrGL_firstn. exact V.
   + unfold st',refresh. cbn [rsOf fst]. rewrite E. apply hd_removelast.
 - split;[|exact I]. unfold st',refresh. cbn [rsOf fst]. rewrite removelast_length,L. lia.
Qed.
End lin3e235_refresh.

Module lin3e235_walk.
Import lin3r_rules lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e20_asc lin3e221_blocks lin3e221_place lin3e221_full
 lin3e221_loop lin3e223_place lin3e223_token lin3e223_cycle lin3e224_rear lin3e227_relay lin3e227_upper lin3e227_walk lin3e230_cross lin3e235_gaps
 lin3e230_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem return_relay n N k i t nn l rs u x Bs a Rt :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in
 let st':=refresh ka (balanceAt ka i t) rs a in
 let r:=denZ (upperP ka) (zone ka st') Rt in
 i0K ka+3<=2*k -> i+16=2*k+1 ->
 2*fourMore k<=N -> fitsK ka nn -> basePair ka k+10<=nn ->
 gates ka j d -> gates ka h f -> carryData ka j d u x ->
 labelsU ka (balanceAt ka i t) rs u x Bs -> ge2 Bs -> (2<=a)%N ->
 exists mid dst w,
 PairInv n N (S k) (S f) (Placed w) l r mid /\
 Walk (relayLeft ka N k i t l) Bs a Rt -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Relay n N (fourMore k) j d l r dst.
Proof.
 intros ka j d h f st' r I L J F Y A T C V0 GB AA.
 assert (I0:i0K ka+1<=2*k) by lia.
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (b:=basePair ka k) in *.
 assert (E1:i4K ka b=j+6) by (unfold b,i4K,basePair,j,nextEight;lia).
 assert (E2:i6K ka b=h) by (unfold b,i6K,basePair,h,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) f).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=f) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,basePair;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (j+6) by (unfold i6K,b,basePair,j,nextEight;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 set (W:=lowerGap ka h f (bigToken u x)).
 assert (M:enables ka (i6K ka b) f) by (rewrite E2;exact (proj1 (proj1 T))).
 destruct (hidden_walk ka nn b f (bigToken u x) (pending ka N (S k) l) r Bs a Rt
   K F ltac:(lia) E3 M U GB AA (gaps_reset _ _ _ _ _ _ _ _ V0)) as (V & mid & P & S1).
 rewrite E1 in P. rewrite E2 in V,S1. fold W r in V,S1.
 assert (Inv:PairInv n N (S k) (S f) (Placed W) l r mid).
 { unfold PairInv. cbv zeta. fold ka. rewrite (proj1 (base_next _ _ I0)).
   split;[lia|]. split;[unfold fourMore in J;lia|exact S1]. }
 assert (Q:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 rewrite <-E2 in T.
 destruct (finish_cycle n N k nn f W l r mid (upperP ka) I0 J F Y T Q V Inv)
   as (_ & _ & s' & m' & C' & Run).
 fold ka b in C',Run. rewrite E2 in C',Run,T.
 exists mid. eexists. exists W. split;[exact Inv|]. split.
 - unfold relayLeft. rewrite (split_pending ka N k l I0 ltac:(unfold fourMore in J;lia)). exact P.
 - split;[exact Run|]. unfold Relay. cbv zeta. fold ka d h f.
   split;[unfold fourMore;lia|]. split;[exact J|]. split;[unfold fourMore,j,nextEight;lia|].
   split;[exact A|]. split;[exact T|]. exists u,x,s',m'. exact (conj C (conj C' eq_refl)).
Qed.
End lin3e235_walk.

Module lin3e235_link.
Import lin3r_rules lin3e36_res lin3e20_zone lin3e20_asc lin3e221_place lin3e221_loop lin3e223_place lin3e223_cycle lin3e38_fin lin3e224_rear
 lin3e34_tr lin3e227_relay lin3e227_upper lin3e228_capacity lin3e38_up lin3e228_free lin3e228_loop lin3e229_facts lin3e230_cross lin3e235_gaps
 lin3e230_loop lin3e235_walk lin3e235_refresh.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition resumed n N k i t l Rt st a c :=
 let ka:=level n in let st':=refresh ka (balanceAt ka i t) (rsOf st) a in
 length (rsOf st')=length (rsOf st) /\ hasSpace st' /\
 exists mid dst w,
 PairInv n N (S k) (S (twoExtra (twoExtra t))) (Placed w) l
   (denZ (upperP ka) (zone ka st') Rt) mid /\
 c -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Loop n N (fourMore k) (nextEight i) (twoExtra t) l Rt st' dst.
Theorem return_loop n N k i t l st u x Bs a Rt j :
 let ka:=level n in let d:=balanceAt ka i t in
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> fits ka d st ->
 carryData ka (nextEight i) (twoExtra t) u x ->
 labelsU ka d (rsOf st) u x Bs -> ge2 Bs -> (2<=a)%N ->
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z ->
 resumed n N k i t l Rt st a (Walk (relayLeft ka N k i t l) Bs a Rt).
Proof.
 intros ka d I E J W A F C L B S0a Y.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ I E W) as U.
 assert (G:gates ka i t).
 { pose proof (H 0 (Nat.le_0_l _)) as V. rewrite !Nat.add_0_r in V. exact (proj1 V). }
 assert (T:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 destruct (refresh_ok ka i t st a K G T A F Y) as (O & P & V).
 destruct (return_relay n N k i t _ l (rsOf st) u x Bs a Rt I E J U (le_n _)
    (proj1 T) M C L B S0a) as (mid & dst & w & Inv & S1 & S2 & R).
 split;[exact P|]. split;[exact V|]. exists mid,dst,w.
 exact (conj Inv (conj S1 (conj S2 (conj O R)))).
Qed.
End lin3e235_link.

Module lin3e236_stack.
Import lin3r_rules lin3b2_rle lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e20_asc lin3e221_blocks lin3e221_place
 lin3e221_full lin3e221_loop lin3e223_place lin3e223_token lin3e223_cycle lin3e38_fin lin3e224_rear lin3e34_tr lin3e227_relay lin3e227_upper
 lin3e228_capacity lin3e38_up lin3e228_free lin3e228_loop lin3e229_facts lin3e227_walk lin3e230_cross lin3e235_gaps lin3e230_loop lin3e9_ret.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem stacked_relay n N k i t nn l rs u x Bs a Rt extra a0 R0 :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in
 let st':=refresh ka (balanceAt ka i t) rs a in
 let r:=denZ (upperP ka) (zone ka st') Rt in
 i0K ka+3<=2*k -> i+16=2*k+1 ->
 2*fourMore k<=N -> fitsK ka nn -> basePair ka k+10<=nn ->
 gates ka j d -> gates ka h f -> carryData ka j d u x ->
 labelsU ka (balanceAt ka i t) rs u x Bs -> ge2 Bs -> ge2 extra -> (2<=a0)%N ->
 gapsR extra ([S0]^^(N.to_nat (a0-2)) *> den R0 0inf) =
 [S0]^^(N.to_nat (a-2)) *> den Rt 0inf ->
 exists mid dst w,
 PairInv n N (S k) (S f) (Placed w) l r mid /\
 Walk (relayLeft ka N k i t l) (extra++Bs) a0 R0 -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Relay n N (fourMore k) j d l r dst.
Proof.
 intros ka j d h f st' r I L J F Y A T C V0 GB GE AA EQ.
 assert (BB:ge2 (extra++Bs)) by (unfold ge2;apply Forall_app;auto).
 pose proof (gaps_reset ka (balanceAt ka i t) rs u x Bs a Rt V0) as Reset.
 rewrite <- EQ, <- lin3e9_ret.gapsR_app in Reset.
 assert (I0:i0K ka+1<=2*k) by lia.
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (b:=basePair ka k) in *.
 assert (E1:i4K ka b=j+6) by (unfold b,i4K,basePair,j,nextEight;lia).
 assert (E2:i6K ka b=h) by (unfold b,i6K,basePair,h,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) f).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=f) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,basePair;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (j+6) by (unfold i6K,b,basePair,j,nextEight;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 set (W:=lowerGap ka h f (bigToken u x)).
 assert (M:enables ka (i6K ka b) f) by (rewrite E2;exact (proj1 (proj1 T))).
 destruct (hidden_walk ka nn b f (bigToken u x) (pending ka N (S k) l) r (extra++Bs) a0 R0
   K F ltac:(lia) E3 M U BB AA Reset) as (V & mid & P & S1).
 rewrite E1 in P. rewrite E2 in V,S1. fold W r in V,S1.
 assert (Inv:PairInv n N (S k) (S f) (Placed W) l r mid).
 { unfold PairInv. cbv zeta. fold ka. rewrite (proj1 (base_next _ _ I0)).
   split;[lia|]. split;[unfold fourMore in J;lia|exact S1]. }
 assert (Q:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 rewrite <-E2 in T.
 destruct (finish_cycle n N k nn f W l r mid (upperP ka) I0 J F Y T Q V Inv)
   as (_ & _ & s' & m' & C' & Run).
 fold ka b in C',Run. rewrite E2 in C',Run,T.
 exists mid. eexists. exists W. split;[exact Inv|]. split.
 - unfold relayLeft. rewrite (split_pending ka N k l I0 ltac:(unfold fourMore in J;lia)). exact P.
 - split;[exact Run|]. unfold Relay. cbv zeta. fold ka d h f.
   split;[unfold fourMore;lia|]. split;[exact J|]. split;[unfold fourMore,j,nextEight;lia|].
   split;[exact A|]. split;[exact T|]. exists u,x,s',m'. exact (conj C (conj C' eq_refl)).
Qed.
Import lin3e235_refresh lin3e235_link.
Theorem stacked_loop n N k i t l st u x Bs a Rt j extra a0 R0 :
 let ka:=level n in let d:=balanceAt ka i t in
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> fits ka d st ->
 carryData ka (nextEight i) (twoExtra t) u x ->
 labelsU ka d (rsOf st) u x Bs -> ge2 Bs -> ge2 extra -> (2<=a0)%N ->
 gapsR extra ([S0]^^(N.to_nat (a0-2)) *> den R0 0inf) =
 [S0]^^(N.to_nat (a-2)) *> den Rt 0inf ->
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z ->
 resumed n N k i t l Rt st a (Walk (relayLeft ka N k i t l) (extra++Bs) a0 R0).
Proof.
 intros ka d I E J W A F C L B GE S0a EQ Y.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ I E W) as U.
 assert (G:gates ka i t).
 { pose proof (H 0 (Nat.le_0_l _)) as V. rewrite !Nat.add_0_r in V. exact (proj1 V). }
 assert (T:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 destruct (refresh_ok ka i t st a K G T A F Y) as (O & P & V).
 destruct (stacked_relay n N k i t _ l (rsOf st) u x Bs a Rt extra a0 R0 I E J U (le_n _)
    (proj1 T) M C L B GE S0a EQ) as (mid & dst & w & Inv & S1 & S2 & R).
 split;[exact P|]. split;[exact V|]. exists mid,dst,w.
 exact (conj Inv (conj S1 (conj S2 (conj O R)))).
Qed.
End lin3e236_stack.

Module lin3e240_guard.
Import lin3k_phi lin3e38_lvk lin3e240_wake lin3e240_count lin3e136_gap lin3e213_train lin3e213_contact lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition scales4 q p := (10<=p /\ p+3<=q<=3*p)%nat.
Definition within4 q I := 8<=I /\ 2*I<=3*p4 q.
Lemma wake_space q p : scales4 q p ->
 Z.of_nat (wakeCost q)+100<=p4 p /\ 64*p4 p<=p4 q /\
 Z.of_nat (6*Lp p)=8*p4 p-2.
Proof.
 intros (H & D). pose proof (scale_square p H).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as A. rewrite !fourS in A.
 pose proof (p4_Lp p) as B. rewrite fourS in B.
 split;[|lia].
 unfold wakeCost. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_add,<-mf_Z. unfold mfZ.
 assert (Z.of_nat q<=3*Z.of_nat p) by lia. nia.
Qed.
Theorem wake_guards q p I : scales4 q p -> within4 q I ->
 (1<=p)%nat /\ (1<=q)%nat /\ 8<=I /\
 2*I+Z.of_nat (wakeCost q)+10<=8*p4 q /\
 (wakeCost q<=6*Lp p)%nat /\ Z.of_nat (wakeCost q)<=wakeF q I /\
 p4 q<=2*wakeV q p I /\ wakeV q p I<=4*p4 q.
Proof.
 intros S0a M. destruct (wake_space _ _ S0a) as (A & B & D).
 unfold wakeV,wakeF. destruct S0a as (J & K). unfold within4 in M. lia.
Qed.
Lemma wake_band q D : (10<=q)%nat -> p4 q<=2*D -> 2*D<3*p4 q ->
 within4 q (value q D).
Proof.
 intros Q L U. pose proof (base_range q).
 pose proof (p4_lin q ltac:(lia)) as B. rewrite <-p4_eq in B.
 unfold within4,value. lia.
Qed.
End lin3e240_guard.

Module lin3e240_train.
Import lin3e17_val lin3e82_word lin3e213_train lin3e214_end lin3e240_guard lin3e116_abs lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition phase4 q I : sst := (KE,[0%nat],q,I).
Definition marked4 p I := 4*I+6-2*p4 (S p).
Lemma mark4 q p I :
 scales4 q (S p) -> p4 q<=2*I ->
 vmk (phase4 q I) (6*lin3e0_fastphi.LpF p)=Some (phase4 (S q) (marked4 p I)).
Proof.
 intros H A. destruct (wake_space _ _ H) as (B & D & _).
 destruct H as (P & Q). destruct (bres_spec I) as (_ & _ & R).
 set (L:=lval [0%nat] q I).
 assert (W:I<=L<=I+3) by (unfold L,lval;change (hv [0%nat]) with 0;lia).
 assert (E:Z.of_N (6*lin3e0_fastphi.LpF p)=2*p4 (S p)-2) by (rewrite p4_eq;apply sixLz).
 pose proof (scale_square (S p) P).
 assert (Y:16*Z.of_nat q+24<=2*p4 (S p)-2) by nia.
 unfold phase4,vmk,marked4. cbv zeta. fold L. rewrite E.
 replace (4*I+6-2*p4 (S p)) with (4*I+4-(2*p4 (S p)-2)) by ring.
 destruct (bres I) as [|[|[|[|b]]]];try lia.
 all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end; reflexivity.
Qed.
Theorem train4 q p I :
 scales4 q p -> p4 q<=2*I ->
 vtrain (phase4 q I) (dtsN p)=Some (phase4 (p+q) (trv p I)).
Proof.
 intros H D. destruct (wake_space _ _ H) as (A & B & _).
 destruct p as [|[|p]];try (destruct H;lia).
 rewrite dtsN_S. cbn [vtrain]. rewrite (mark4 _ _ _ H D).
 set (J:=marked4 (S p) I).
 assert (M:bres J=2%nat).
 { unfold J,marked4. rewrite p4_eq. apply bres2.
   replace (4*I+6-2*4^Z.of_nat (S (S p))) with (4*I+4-(2*4^Z.of_nat (S (S p))-2)) by ring.
   apply bres_step. }
 assert (T:thr p (lval [0%nat] (S q) J)=true).
 { apply thr_suff. rewrite <-p4_eq. unfold lval. rewrite M.
   change (hv [0%nat]) with 0. unfold J,marked4. rewrite (fourS (S p)) in B |- *.
   pose proof (four_pos (S p)). lia. }
 unfold phase4. rewrite (vtrain_dts KE (or_intror eq_refl) [0%nat] p (S q) J M),T.
 replace (S p+S q)%nat with (S (S p)+q)%nat by lia.
 unfold J,marked4. rewrite p4_eq. reflexivity.
Qed.
End lin3e240_train.

Module lin3e240_finish.
Import lin3e82_word lin3e93_frz lin3e107_cfold lin3e240_count lin3e213_train lin3e240_guard lin3e116_abs lin3e240_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition trainValue4 q p I := trv p (wakeV q p I).
Definition out4 q p g I : sst :=
 (K1,[0%nat],(2+(p+q))%nat,16*trainValue4 q p I+16-Z.of_nat g).
Lemma train_bounds q p I : scales4 q p -> within4 q I ->
 let J:=trainValue4 q p I in
 bres J=2%nat /\ p4 (p+q)<=3*J /\ J<=4*p4 (p+q).
Proof.
 intros S0a H J.
 destruct (wake_guards _ _ _ S0a H) as (P & _ & _ & _ & _ & _ & L & U).
 destruct (wake_space _ _ S0a) as (_ & D & _).
 pose proof (trv_formula p (wakeV q p I)) as E. fold (trainValue4 q p I) J in E.
 split;[unfold J,trainValue4;destruct p;[lia|apply bres_trv]|].
 rewrite p4plus.
 assert (G:4<=p4 p) by (pose proof (scale_square p (proj1 S0a));nia).
 clear - G E D U L.
 revert E D U L G. generalize (wakeV q p I),(p4 p),(p4 q). intros x a b E D U L G.
 assert (A: a*(2*x)>=a*b) by (apply Z.le_ge;apply Z.mul_le_mono_nonneg_l;lia).
 assert (B: a*x<=a*(4*b)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C: a*(64*a)<=a*b) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M: 4*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 ring_simplify in A. ring_simplify in B. ring_simplify in C. ring_simplify in E. lia.
Qed.
Lemma behind4 q p I g : scales4 q p -> within4 q I ->
 StepOKC (awake q p I) (fbehind p g) (length (fbL p g)) (out4 q p g I).
Proof.
 intros H M.
 destruct (wake_guards _ _ _ H M) as (_ & _ & _ & _ & _ & _ & Gate & _).
 pose proof (train4 q p _ H Gate) as T.
 pose proof (vtrainC_ok _ _ _ T) as R. rewrite dts_dtsN in R.
 destruct (train_bounds _ _ _ H M) as (B & A & _).
 assert (V:vend (phase4 (p+q) (trainValue4 q p I)) false (N.of_nat g)=Some (out4 q p g I)).
 { unfold vend,phase4. cbv zeta. rewrite B.
   assert (L:0<=lval [0%nat] (p+q) (trainValue4 q p I)).
   { unfold lval. change (hv [0%nat]) with 0. pose proof (four_pos (p+q)). lia. }
   rewrite (proj2 (Z.leb_le _ _) L). unfold out4. replace (Z.of_N (N.of_nat g)) with (Z.of_nat g) by lia. reflexivity. }
 pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
End lin3e240_finish.

Module lin3e240_pass.
Import lin3r_rules lin3b1_jump lin3e98_frz0 lin3e107_cfold lin3e240_count lin3e213_contact lin3e240_guard lin3e240_finish lin3e77_real lin3m2_ahalf
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem frozen_sweep q p I g :
 scales4 q p -> within4 q I -> Nfz p<=g ->
 StepOKC (waking q I) (fun r=>WOv (S p) *> [S0]^^g *> r)
    (length (fzBL p g)) (out4 q p (g-Nfz p) I).
Proof.
 intros H M D W G R l n r.
 destruct (wake_guards _ _ _ H M) as (P & Q & A & B & C & E & _).
 destruct (counted_wake q p I (g-Nfz p) P Q A B C E W G R l n r)
   as (X & T & u & J & F & L).
 replace (Nfz p+(g-Nfz p)) with g in F,L by lia.
 destruct (behind4 q p I (g-Nfz p) H M X T J l u r) as (Y & V & m & U & K & Z0).
 exists Y,V,m. split;[exact U|]. split;[|lia].
 rewrite WOv_fzB by exact P. exact (evstep_trans _ _ _ _ F K).
Qed.
Definition left4 q p D B g l r dst :=
 let I:=value q D in let s:=out4 q p (g-Nfz p) I in
 exists Y V m, Rep s Y V /\
 m+clS s Y+N.to_nat V=B+length (fzBL p g) /\
 dst=cfgS s Y l m ([S0]^^(N.to_nat V) *> r).
Theorem pass4 q p D B g l r :
 scales4 q p -> Nfz p<=g -> (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 ready q D B ->
 exists dst, point q D B l (WOv (S p) *> [S0]^^g *> r) -[tm]->* dst /\
 left4 q p D B g l r dst.
Proof.
 intros H G (A & U) (J & Z0 & C).
 assert (Q:10<=q) by (destruct H;lia).
 pose proof (wake_band _ _ Q A U) as M.
 destruct (expose q _ _ _ ltac:(lia) J) as (W & R & E & Eq).
 destruct (frozen_sweep q p _ g H M G _ _ R l (counter q D B) r) as (Y & V & m & T & Run & L).
 rewrite Nat2N.id in Run,L.
 unfold point. rewrite Eq. eexists. split;[exact Run|].
 exists Y,V,m. split;[exact T|]. split;[|reflexivity].
 change (clS (waking q (value q D)) W=cellsFN (evenF q) (atJ q D)) in E.
 unfold lin3e190_merge.mass in C. lia.
Qed.
End lin3e240_pass.

Module lin3e249_guard.
Import lin3k_phi lin3e240_wake lin3e240_count lin3e240_guard lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition scales5 q p := scales4 q p /\ 1024*p4 p<=p4 q.
Definition within5 q I := p4 q<=3*I /\ 16*I<=31*p4 q.
Theorem wake5_guards q p I : scales5 q p -> within5 q I ->
 (1<=p)%nat /\ (1<=q)%nat /\ 8<=I /\
 2*I+Z.of_nat (wakeCost q)+10<=8*p4 q /\
 (wakeCost q<=6*Lp p)%nat /\ Z.of_nat (wakeCost q)<=wakeF q I /\
 p4 q<=16*wakeV q p I /\ 3*wakeV q p I<=10*p4 q.
Proof.
 intros (S0a & L) M. destruct (wake_space _ _ S0a) as (A & B & D).
 unfold wakeV,wakeF. destruct S0a as (J & K). unfold within5 in M. lia.
Qed.
End lin3e249_guard.

Module lin3e249_range.
Import lin3e240_count lin3e213_train lin3e116_abs lin3e214_end lin3e240_finish lin3e249_guard lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train5_bounds q p I : scales5 q p -> within5 q I ->
 let J:=trainValue4 q p I in
 bres J=2%nat /\ p4 (p+q)<=32*J /\ 2*J<=7*p4 (p+q).
Proof.
 intros H M J.
 destruct (wake5_guards _ _ _ H M) as (P & _ & _ & _ & _ & _ & L & U).
 destruct H as ((K & _) & D).
 pose proof (trv_formula p (wakeV q p I)) as E. fold (trainValue4 q p I) J in E.
 split;[unfold J,trainValue4;destruct p;[lia|apply bres_trv]|].
 rewrite p4plus.
 assert (G:4<=p4 p) by (pose proof (scale_square p K);nia).
 clear - G E D U L.
 revert E D U L G. generalize (wakeV q p I),(p4 p),(p4 q). intros x a b E D U L G.
 assert (A: a*(16*x)>=a*b) by (apply Z.le_ge;apply Z.mul_le_mono_nonneg_l;lia).
 assert (B: a*(3*x)<=a*(10*b)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C: a*(1024*a)<=a*b) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M: 4*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 ring_simplify in A. ring_simplify in B. ring_simplify in C. ring_simplify in E. lia.
Qed.
End lin3e249_range.

Module lin3e249_train.
Import lin3e17_val lin3e82_word lin3e213_train lin3e214_end lin3e240_guard lin3e116_abs lin3e240_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma mark5 q p I :
 scales4 q (S p) -> 1024*p4 (S p)<=p4 q -> p4 q<=16*I ->
 vmk (phase4 q I) (6*lin3e0_fastphi.LpF p)=Some (phase4 (S q) (marked4 p I)).
Proof.
 intros H C A. destruct (wake_space _ _ H) as (B & D & _).
 destruct H as (P & Q). destruct (bres_spec I) as (_ & _ & R).
 set (L:=lval [0%nat] q I).
 assert (W:I<=L<=I+3) by (unfold L,lval;change (hv [0%nat]) with 0;lia).
 assert (E:Z.of_N (6*lin3e0_fastphi.LpF p)=2*p4 (S p)-2) by (rewrite p4_eq;apply sixLz).
 pose proof (scale_square (S p) P).
 assert (Y:16*Z.of_nat q+24<=2*p4 (S p)-2) by nia.
 unfold phase4,vmk,marked4. cbv zeta. fold L. rewrite E.
 replace (4*I+6-2*p4 (S p)) with (4*I+4-(2*p4 (S p)-2)) by ring.
 destruct (bres I) as [|[|[|[|b]]]];try lia.
 all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end; reflexivity.
Qed.
Theorem train5 q p I :
 scales4 q p -> 1024*p4 p<=p4 q -> p4 q<=16*I ->
 vtrain (phase4 q I) (dtsN p)=Some (phase4 (p+q) (trv p I)).
Proof.
 intros H C D. destruct (wake_space _ _ H) as (A & B & _).
 destruct p as [|[|p]];try (destruct H;lia).
 rewrite dtsN_S. cbn [vtrain]. rewrite (mark5 _ _ _ H C D).
 set (J:=marked4 (S p) I).
 assert (M:bres J=2%nat).
 { unfold J,marked4. rewrite p4_eq. apply bres2.
   replace (4*I+6-2*4^Z.of_nat (S (S p))) with (4*I+4-(2*4^Z.of_nat (S (S p))-2)) by ring.
   apply bres_step. }
 assert (T:thr p (lval [0%nat] (S q) J)=true).
 { apply thr_suff. rewrite <-p4_eq. unfold lval. rewrite M.
   change (hv [0%nat]) with 0. unfold J,marked4. rewrite (fourS (S p)) in B,C |- *.
   pose proof (four_pos (S p)). lia. }
 unfold phase4. rewrite (vtrain_dts KE (or_intror eq_refl) [0%nat] p (S q) J M),T.
 replace (S p+S q)%nat with (S (S p)+q)%nat by lia.
 unfold J,marked4. rewrite p4_eq. reflexivity.
Qed.
End lin3e249_train.

Module lin3e292_train.
Import lin3e17_val lin3e82_word lin3e213_train lin3e214_end lin3e240_guard lin3e116_abs lin3e240_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition tag (o:bool) := if o then K1 else KE.
Definition headAt (o:bool) := if o then [] else [0%nat].
Definition lane o q I : sst := (tag o,headAt o,q,I).
Lemma lval_at o q I : I<=lval (headAt o) q I<=I+3.
Proof.
 destruct (bres_spec I) as (_ & _ & D).
 unfold lval. replace (hv (headAt o)) with 0 by (destruct o;reflexivity). lia.
Qed.
Lemma first_mark o q p I : scales4 q (S p) -> p4 q<=3*I ->
 (o=true -> Nat.even (bres I)=true) ->
 vmk (lane o q I) (6*lin3e0_fastphi.LpF p)=Some (lane o (S q) (marked4 p I)).
Proof.
 intros H A C. destruct (wake_space _ _ H) as (B & D & _).
 destruct H as (P & Q). destruct (bres_spec I) as (_ & _ & R).
 pose proof (lval_at o q I) as W.
 assert (E:Z.of_N (6*lin3e0_fastphi.LpF p)=2*p4 (S p)-2) by (rewrite p4_eq;apply sixLz).
 pose proof (scale_square (S p) P).
 assert (Y:16*Z.of_nat q+24<=2*p4 (S p)-2) by nia.
 unfold lane,vmk,marked4. cbv zeta. rewrite E.
 replace (4*I+6-2*p4 (S p)) with (4*I+4-(2*p4 (S p)-2)) by ring.
 destruct o;cbn [tag] in *;[specialize (C eq_refl)|].
 all:destruct (bres I) as [|[|[|[|b]]]];try lia;try discriminate.
 all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end; reflexivity.
Qed.
Theorem train_after o q p I :
 scales4 q p -> p4 q<=3*I -> (o=true -> Nat.even (bres I)=true) ->
 vtrain (lane o q I) (dtsN p)=Some (lane o (p+q) (trv p I)).
Proof.
 intros H D C. destruct (wake_space _ _ H) as (A & B & _).
 destruct p as [|[|p]];try (destruct H;lia).
 rewrite dtsN_S. cbn [vtrain]. rewrite (first_mark _ _ _ _ H D C).
 set (J:=marked4 (S p) I).
 assert (M:bres J=2%nat).
 { unfold J,marked4. rewrite p4_eq. apply bres2.
   replace (4*I+6-2*4^Z.of_nat (S (S p))) with (4*I+4-(2*4^Z.of_nat (S (S p))-2)) by ring.
   apply bres_step. }
 assert (T:thr p (lval (headAt o) (S q) J)=true).
 { apply thr_suff. rewrite <-p4_eq. pose proof (lval_at o (S q) J).
   unfold J,marked4 in *. rewrite (fourS (S p)) in *.
   pose proof (four_pos (S p)). lia. }
 assert (K:tag o=K1 \/ tag o=KE) by (destruct o;[left|right];reflexivity).
 unfold lane. rewrite (vtrain_dts (tag o) K (headAt o) p (S q) J M),T.
 replace (S p+S q)%nat with (S (S p)+q)%nat by lia.
 unfold J,marked4. rewrite p4_eq. reflexivity.
Qed.
End lin3e292_train.

Module lin3e449_law.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge lin3e213_pair
 lin3e104_cst lin3e92_inv lin3e27_merge lin3e35_size lin3e35_mwin lin3e212_cost lin3e20_asc lin3e9_unit lin3e9_inv lin3e35_wok lin3e220_merge
 lin3e28_free lin3e449_band lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition wide_band ka i j :=
 12*Z.of_nat (PK ka)+16+4*remT ka i j<=6*4^Z.of_nat (PK ka).
Definition paidWide ka i j rho n :=
 (rho<LpN (sizeM ka))%N /\
 Z.of_N (demand (PK ka) rho)=billM ka i j /\
 3*Z.of_N rho+Z.of_N n+3=gainM ka i j /\
 p4 (sizeM ka)<billM ka i j /\ billM ka i j<3*p4 (sizeM ka).
Theorem wide_merge ka i j l Xs w r s n :
 (3<=ka)%nat -> (2<=j)%nat -> valOKh ka i j -> wide_band ka i j ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i j in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidWide ka i j rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof.
 intros K J V A W P t T Hs U Hb.
 unfold wide_band in A. fold P t in A.
 pose proof (threshold6 ka K) as Hh. pose proof (D0_K ka K) as ED.
 fold P in Hh,ED.
 assert (S1 : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 +
    Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) < KR P - 4*t).
 { clear - Hh A. lia. }
 assert (S3:0<=2*4^Z.of_nat (S P)-(KR P+Cw (S P) true)+Z.of_N (6*LpN P-6)+4*t<=6*4^Z.of_nat P)
   by (rewrite ED;lia).
 destruct (mergeB_trail true P (ka+4) (hK ka) s n (KR P) t (clK ka) Hs Hb U S1 S3
    (remT_resH ka K i j J V) ltac:(rewrite ED;exact (mwin_K ka K)))
   as (q & rho & m & EM & EP & OG & PE).
 cbv zeta in EP,PE. replace (2*S P+2)%nat with (PEof P) in EP by (unfold PEof;lia). subst q.
 destruct (lin3e17_valb.mergeB_ok (S P) s n _ _ _ rho m (N.of_nat w) (ls l (btoks Xs)) r
    EM ltac:(lia)) as (_ & I & Run).
 exists rho,m. split.
 - unfold paidWide,billM,sizeM,gainM. fold P t. split;[exact I|]. split.
   + unfold demand,lin3e212_merge.debit.
     rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
       ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
     rewrite N.sub_diag,PE. reflexivity.
   + split;[exact OG|]. rewrite p4_eq. split.
     * exact (merge_floor P (szPL ka 0 K) t T).
     * pose proof (PZ ka K). pose proof (lZ ka K).
       apply (high_ceiling ka K t). fold P. lia.
 - replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Run by lia. exact Run.
Qed.
End lin3e449_law.

Module lin3e450_choice.
Import lin3e51_wake lin3r_rules lin3r_round lin3b1_jump lin3d25_train lin3e213_contact lin3e38_lvk lin3e213_train lin3e212_merge lin3e213_pair
 lin3e216_room lin3e9_inv lin3e220_boundary lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e449_law lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem wide_choice ka i j rho m w l Xs p r :
 paidWide ka i j rho m -> 4<=w ->
 let q:=sizeM ka in let d:=signedM ka i j w in let B:=massM ka rho m w in
 let X:=ls l (btoks Xs) in let c:=endAt q p d B X r in
 mergedM ka l Xs w (trainR (dts p) r) rho m -[tm]->* c /\
 PairBoundary q p d B X r c /\
 ((Z.of_nat w<billM ka i j+4)%Z <-> (1<=atJ q d)%N) /\
 ((billM ka i j+4<=Z.of_nat w)%Z <-> atJ q d=0%N) /\
 ((d+Z.of_nat (cOv q)<=0)%Z ->
    Z.of_nat (residueM ka i j w)=(-d-Z.of_nat (cOv q))%Z /\
    c -[tm]->+ released q p d (countM ka i j) l Xs r).
Proof.
 intros (I & D & G & _) W q d B X c.
 assert (J:(rho<=maxSN (evenF q))%N) by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 assert (E:debt q rho (w-4)=d).
 { unfold debt,d,signedM,q,evenF,sizeM,demand in *. lia. }
 pose proof (signed_contact q rho (N.to_nat m) (w-4) p X r J) as P.
 cbv zeta in P. rewrite E in P. fold B in P. destruct P as (U & H).
 split;[exact U|]. split;[exact H|].
 destruct (select_contact _ _ _ _ _ _ _ H) as (A & A0 & _).
 split;[unfold d,signedM in *;lia|]. split;[unfold d,signedM in *;lia|].
 intro Z0. pose proof (full_pair q p d B l Xs r c H Z0) as V.
 cbv zeta in V. replace (B-(cellsFN (evenF q) 0+Z.to_nat (-d))) with (countM ka i j) in V.
 - exact V.
 - unfold B,massM. fold q. rewrite (count_zero _ _ _ _ _ J E ltac:(lia)).
   unfold countM. lia.
Qed.
Lemma wide_ample ka i j rho m w z :
 5<=sizeM ka -> S (sizeM ka)<=z ->
 paidWide ka i j rho m -> (2*p4 z<=Z.of_nat w)%Z ->
 (signedM ka i j w+Z.of_nat (cOv (sizeM ka)) <= -p4 z)%Z.
Proof.
 intros K Q (_ & _ & _ & _ & H) W.
 pose proof (compare_p4 _ _ Q) as Y. rewrite fourS in Y.
 pose proof (lin3e38_lvk.p4_lin _ K) as T. rewrite <-p4_eq in T.
 pose proof (proj1 (cOv_spec (sizeM ka))). unfold signedM. lia.
Qed.
End lin3e450_choice.

Module lin3h08_back.
Import Individual62 lin3e9_inv lin3r_round lin3e234_fall.
Local Open Scope nat_scope.
Lemma over_frozen l Bs f a t r : (2<=a)%N ->
 overflow3 l Bs f a t r=
 lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S (N.to_nat a-2))) (lin3m2_ahalf.WOv f *> [S0]^^t *> r).
Proof.
 intro A. unfold overflow3,lin3w_wipe.CHr.
 rewrite <-(app_nil_r (repeat Tp (S (N.to_nat a-2)))),rs_repP.
 set (v:=N.to_nat a-2). replace (N.to_nat a) with (S (S v)) by (unfold v;lia). reflexivity.
Qed.
End lin3h08_back.
