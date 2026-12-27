(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e115_to_e362_gate
 e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e20_to_ex5_tie e213_to_e220_choice
 e213_to_e221_partial e222_to_e364_carry e227_to_e610_mature e229_to_e549_four e232_to_e493_land e234_to_h08_back e246_to_h10_exit e246_to_i25_sizes
 e259_to_i38_budget e27_to_e28_merge e27_to_xv8_fall e309_factors_to_numbers e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e33_to_e115_p10
 e343_to_e695_law e35_to_e702_cancel e36_to_e78_old e38_to_e579_speed e39_to_w08_pow e445_to_i49_final e491_to_e706_join e499_to_e512_hit
 e516_to_e715_compare e51_to_e111_item e51_to_e93_frz e547_to_h17_limit e713_to_e722_cap e714_to_x04_gap e74_to_e196_spill e77_to_perf_ta
 e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e448_cross.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e221_loop lin3e36_resK lin3e368_origin lin3e137_cnt lin3e221_blocks lin3e221_place
 lin3e35_size lin3e221_cross lin3e20_asc lin3e9_unit lin3e212_merge lin3e92_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition before_merge ka i t w l r :=
 let P:=PK ka in let z:=Z.to_N (remT ka i (2+t)) in
 Arr l (blocks ka i t) P (exS P z) (exN P z) (6*LpN P-4) (trainS P (N.of_nat w) r).
Definition arrival_data ka i t :=
 let P:=PK ka in let z:=remT ka i (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z.
Theorem cross_placed n irr k t w l r c nn :
 let ka:=level n in let i:=firstIndex irr k in let N:=cntA (S n) irr in
 2*S k<=N -> fitsK ka nn -> pairBase ka irr k+4<=nn ->
 enables ka i t -> slot n irr k t (Placed w) l r c ->
 arrival_data ka i t /\
 c -[tm]->+ before_merge ka i t w (restAt ka irr N (S k) l) r.
Proof.
 intros ka i N C F J E (I & _ & A & _ & ->).
 fold ka N in I,A |- *.
 rewrite (split_at ka irr N k l I C).
 pose proof (proj1 (index_step ka irr k I)) as X. fold i in X.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (hl_K ka K) as L.
 rewrite <-X in E.
 destruct (cross_all ka nn _ t (restAt ka irr N (S k) l) (trainS (PK ka) (N.of_nat w) r)
    (6*LpN (PK ka)) K F J A E ltac:(clear - L;lia)) as (Y & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;lia).
 rewrite <-X. exact (conj (conj Y (conj S1 (conj U D))) P).
Qed.
End lin3e448_cross.

Module lin3e450_end.
Import lin3r_rules lin3e213_contact lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e92_inv lin3e220_choice lin3e221_blocks
 lin3e221_place lin3e221_full lin3e449_law lin3e448_cross lin3e223_token lin3e223_place lin3e450_choice lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition after_wide ka i t w l r :=
 walkS l (blocks ka i t) (N.of_nat (5+countM ka i (2+t))) (frozenM ka i t w r).
Theorem wide_overflow ka i t w l r :
 let q:=sizeM ka in let j:=2+t in let z:=upperP ka in
 3<=ka -> valOKh ka i j -> wide_band ka i j -> arrival_data ka i t ->
 (2*p4 z<=Z.of_nat w)%Z ->
 atJ q (signedM ka i j w)=0%N /\
 (p4 z<=Z.of_nat (residueM ka i j w))%Z /\
 sufficient ka (countM ka i j) /\
 before_merge ka i t w l r -[tm]->+ after_wide ka i t w l r.
Proof.
 intros q j z K V Band (Y & S1 & U & D) W.
 assert (N0:5<=q) by (unfold q,sizeM,PEof,PK;lia).
 assert (Z0:S q<=z) by (unfold z;rewrite (proj1 (sizes_upper ka));unfold q in *;lia).
 pose proof (compare_p4 6 z ltac:(lia)) as L. change (4096<=p4 z)%Z in L.
 assert (W0:4100<=w) by (clear -L W;lia).
 destruct (wide_merge ka i j l (blocks ka i t) w r _ _ K ltac:(unfold j;lia)
   V Band W0 Y S1 U D) as (rho & m & M & R).
 pose proof (wide_ample ka i j rho m w z N0 Z0 M W) as A.
 destruct (wide_choice ka i j rho m w l (blocks ka i t) 0 r M ltac:(lia))
   as (Q & _ & _ & Zero & T).
 destruct (T ltac:(clear -A L;lia)) as [B X].
 split;[apply Zero;unfold signedM in A;lia|]. split;[lia|].
 split;[exact (carry_funds ka i j K Y)|].
 exact (progress_trans _ _ _ _ R (evstep_progress_trans _ _ _ _ Q X)).
Qed.
End lin3e450_end.

Module lin3e450_trail.
Import lin3r_rules lin3b2_rle lin3e221_blocks lin3e221_place lin3e221_full lin3e36_res lin3e36_resK lin3e92_inv lin3e108_l1s lin3e326_tokens
 lin3e37_lean lin3e220_choice lin3e326_convert lin3e448_cross lin3e449_law lin3e450_end lin3e223_place lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma wide_change ka nn a i t w l R :
 3<=ka -> fitsK ka nn -> 4<=a<=nn -> i=i0K ka+(a-2) -> 1<=t ->
 valOKh ka i (2+t) -> enables ka i t -> sufficient ka (countM ka i (2+t)) ->
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf /\
 TrL ka a t (N.of_nat (countM ka i (2+t)+3)) [] Rt l (after_wide ka i t w l (den R 0inf)).
Proof.
 intros K F A I T V E S.
 destruct (frozen_runs ka i t w R) as [Rt H].
 exists Rt. split;[exact H|]. unfold after_wide. rewrite H.
 pose proof (proj2 (enable_down ka i t (t+1) K E ltac:(lia))) as C.
 assert (V1:valOKh ka i (t+1)) by (unfold valOKh in *;lia).
 set (m:=countM ka i (2+t)).
 pose proof (truncated_walk ka nn a t (N.of_nat (m+3)) Rt l K F A T) as L.
 cbv zeta in L. rewrite <-I in L.
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in L by lia.
 exact (L V1 C).
Qed.
Theorem wide_truncated ka nn a i t w l R :
 3<=ka -> fitsK ka nn -> 4<=a<=nn -> i=i0K ka+(a-2) -> 1<=t ->
 valOKh ka i (2+t) -> enables ka i t -> wide_band ka i (2+t) ->
 arrival_data ka i t -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 let g:=N.of_nat (countM ka i (2+t)+3) in
 (L6K ka<=g)%N /\ (p4 (upperP ka)<=Z.of_nat (residueM ka i (2+t) w))%Z /\
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf /\
 before_merge ka i t w l (den R 0inf) -[tm]->+ after_wide ka i t w l (den R 0inf) /\
 TrL ka a t g [] Rt l (after_wide ka i t w l (den R 0inf)).
Proof.
 intros K F A I T V E B D W g.
 destruct (wide_overflow ka i t w l (den R 0inf) K V B D W) as (_ & Pay & S & P).
 destruct (wide_change ka nn a i t w l R K F A I T V E S) as (Rt & H & End).
 split;[exact (ample_trail _ _ K S)|]. split;[exact Pay|].
 exists Rt. exact (conj H (conj P End)).
Qed.
End lin3e450_trail.

Module lin3e700_cross.
Import Individual62 lin3r_rules lin3e115_entry lin3e137_cnt lin3e213_pair lin3e221_full lin3e221_loop lin3e223_cycle lin3e368_origin lin3e369_cycle
 lin3e36_res lin3e36_resK lin3e221_place lin3e222_child lin3e222_five lin3e222_pair lin3e448_cross lin3e699_pin lin3e93_sweep.
Local Open Scope nat_scope.
Definition fourthArrival n irr k i t l r g :=
 let ka:=level n in
 before_merge ka (i+6) (S (S t)) (produced ka i t)
    (restAt ka irr (cntA (S n) irr) (fourMore k) l) (olderGap ka g r).
Theorem finish_partial n irr k nn t W l r c z :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 i0K ka+2<=i -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 fourthFailure ka i t -> S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 slot n irr (S k) (S t) (Placed W) l r c ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 (p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 arrival_data ka (i+6) (S (S t)) /\
 c -[tm]->+ fourthArrival n irr k i t l r g.
Proof.
 intros ka N b i I J F Y (A & B & C & D & _) U R H g w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
 destruct (pay_bound ka z g K U V) as (Pay & Bound).
 unfold fourMore in J.
 assert (L:forall h, k<=h -> i6K ka (pairBase ka irr h)=i+2*(h-k) /\
    pairBase ka irr h=b+2*(h-k) /\ i0K ka+2<=firstIndex irr h).
 { unfold b,pairBase,i6K,i,firstIndex in *;(clear - I b ka;lia). }
 destruct (L (S k) ltac:(lia)) as (L1 & Y1 & I1).
 destruct (L (S (S k)) ltac:(clear;lia)) as (L2 & Y2 & I2).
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
 destruct (placement ka nn (pairBase ka irr (S (S k))) (S t) _ _ _ _ K F ltac:(lia) C H1) as (_ & y & Q & State2).
 rewrite L2 in State2. fold w in State2.
 pose proof (pack n irr (S (S k)) _ _ l _ _ I2 ltac:(fold N;lia) State2) as S2.
 assert (E:firstIndex irr (S (S (S k)))=i+6) by (unfold i,firstIndex;lia).
 rewrite <-E in D.
 destruct (cross_placed n irr (S (S (S k))) _ _ _ _ _ nn J F ltac:(fold ka;lia) D S2) as (Z & Run).
 rewrite E in Z,Run.
 exact (conj Bound (conj Z (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Run)))).
Qed.
End lin3e700_cross.

Module lin3e714_unit.
Import lin3e105_skel lin3e707_guard lin3e707_cost lin3e17_val lin3e714_reserve lin3e714_step lin3e714_train lin3e51_sweepv lin3e107_cfold
 lin3e107_sweep lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma full_motion s gs y d :
 vobj s (OA gs y)=Some d ->
 StepOKC s (objsV [OA gs y]) (olen [OA gs y]) d.
Proof.
 intro E. apply sweep_lawC. cbn [vsweepX vobjX]. rewrite E. reflexivity.
Qed.
End lin3e714_unit.

Module lin3e715_saved.
Import lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e223_place lin3e257_measured lin3e504_hist lin3e573_order
 lin3e669_origin lin3e9_unit lin3e659_bound lin3e665_align lin3e105_skel lin3e20_zone lin3e714_digit lin3e714_train lin3e664_prefix lin3e11_inv
 lin3e594_prefix lin3e530_ledger lin3e712_rest lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e547_product.increase lin3e547_product.startMass lin3e547_product.limitMass lin3e309_factors.base_power lin3h17_e546_gate.rootLimit
 lin3e83_law.pK P0K valueAt wideMarker.
Definition taggedGap P g := ranged P g /\ rN g=3.
Lemma marker_digit k q j :
 6<=k -> j<q ->
 (valueAt (lowD k 3) (due k 0) q j mod 4=3)%Z.
Proof.
 intros K H. destruct q as [|q];[lia|].
 pose proof (payment_digit k ltac:(lia)) as B.
 rewrite aged_mark by (exact (proj1 (proj1 (bottom_ready k K)))||lia).
 change ((lam2*valueAt (lowD k 3) (due k 0) q j+kap2K k) mod 4=3)%Z.
 unfold lam2. lia.
Qed.
Lemma tagged_price P x :
 RegSz P -> P mod 4=0 -> (0<=x<=AP P)%Z -> (x mod 4=3)%Z ->
 taggedGap P (Z.to_N (KR P+4-3*x)).
Proof.
 intros R M X D. rewrite (AP_R _ R) in X. rewrite (KR_R _ R).
 pose proof (L_A _ R) as A. pose proof (lin3e38_sz.A_big _ R).
 split.
 - unfold ranged. rewrite p4_eq. lia.
 - apply Nat.mod_divide in M;[|lia]. destruct M as [w M]. apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
Theorem saved_gaps k q :
 let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> length (previousGaps k q)=wideMarker d r q /\
 Forall (taggedGap (upperP k)) (previousGaps k q).
Proof.
 intros d r K.
 destruct (usable d r q (proj1 (bottom_ready k K))) as (J & _ & H).
 unfold previousGaps,passGaps,gapsOf,saved,ledger,tagged. fold d r.
 replace (S q-1) with q by lia.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 assert (L:i<wideMarker d r q) by lia.
 pose proof (Nat.Div0.mul_div_le q 2).
 specialize (H i L).
 change (taggedGap (upperP k) (Z.to_N (KR (upperP k)+4-3*valueAt d r q i))).
 apply tagged_price.
 - exact (regPL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - change (lo2K k<=valueAt d r q i<=AP (upperP k))%Z in H. unfold lo2K in H. lia.
 - exact (marker_digit k q i K ltac:(lia)).
Qed.
End lin3e715_saved.

Module lin3e715_pass.
Import lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_reserve lin3e714_train lin3e714_unit lin3e715_saved lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma rejoin r P q s g :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P ->
 margin r (p4 P) KV 1 q 3 s -> taggedGap P g ->
 exists d,vmk s g=Some d /\ margin r (p4 P) KE 1 q 3 d.
Proof.
 intros R L (Q & U) F ((A & B) & T).
 pose proof (big_price P L) as Y. pose proof (small_cost P q L U) as D.
 destruct (bounds _ _ _ _ _ _ _ R Y D F) as (m & M & H & C).
 destruct F as (F & _). destruct s as [[[j hd] p] I].
 pose proof F as (-> & _ & -> & E).
 assert (J:bres I=3) by (unfold bokP in E;lia).
 destruct (vmk_mgR KV hd q I g m ltac:(lia) M H
     ltac:(rewrite J;change (BQ q<=Z.of_N g)%Z;lia)) as (d & X & V & W).
 exists d. split;[exact X|]. split.
 - eapply vmk_sk;[exact X|exact F|]. rewrite T. reflexivity.
 - eexists. split;[exact V|]. rewrite J in W |- *.
   change (2*zl d=2*zl (KV,hd,q,I))%Z in W.
   change (lin3xs6_rel.dn r*zl (KV,hd,q,I)<=lin3xs6_rel.nu r*(m-256*p4 P))%Z in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*p4 P))%Z.
   lin3xs6_rel.resc.
Qed.
Lemma same_phase r P gs :
 (1<=r)%Z -> 128<=P -> Forall (taggedGap P) gs ->
 forall q s,64<=q -> q+length gs<=limit P ->
 margin r (p4 P) KE 1 q 3 s ->
 exists d,vtrain s gs=Some d /\ margin r (p4 P) KE 1 (q+length gs) 3 d.
Proof.
 intros R L G. induction G as [|g gs [X T] H IH];intros q s Q U F;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (scale_marker r P KE 1 q 3 s g R L ltac:(lia) ltac:(discriminate) F X)
     as (u & E & J). rewrite T in J.
   cbn [vtrain]. rewrite E. replace (q+S (length gs)) with (S q+length gs) by lia.
   exact (IH (S q) u ltac:(lia) ltac:(lia) J).
Qed.
End lin3e715_pass.

Module lin3e717_cap.
Import lin3e9_unit lin3e27_geo lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e573_order lin3e669_origin lin3e38_fin lin3e669_align
 lin3e555_order lin3e659_bound lin3e664_prefix.
Local Open Scope Z_scope.
Local Opaque valueAt lin3e93_sweep.p4 lin3e38_k2.kap2K wideMarker.
Lemma mark_across d r u j :
 LvD d -> (j<u)%nat ->
 valueAt d r u (S j)=4*valueAt d r u j-3*valueAt d r (u-1) j.
Proof.
 intros D J.
 assert (E:capital d (valueAt d r u (S j))=
   4*capital d (valueAt d r u j)-3*capital d (valueAt d r (u-1) j)).
 { rewrite !mass_mark by (exact D || lia). unfold gainAt,muL.
   replace (u-j)%nat with (S (u-S j)) by lia.
   replace (u-1-j)%nat with (u-S j)%nat by lia.
   rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia. ring. }
 pose proof (proj1 (proj2 D)) as L. unfold capital,vL in E.
 apply (Z.mul_reg_l _ _ (dlam d-1) ltac:(lia)). nia.
Qed.
Lemma floor_root k u j :
 (6<=k)%nat -> (j<=u)%nat -> 0<=valueAt (lowD k 3) (due k 0%nat) u j.
Proof.
 intros K J. pose proof (floor_value _ _ _ _ (proj1 (bottom_ready k K)) J) as H.
 change (lo2K k<=valueAt (lowD k 3) (due k 0%nat) u j) in H. unfold lo2K in H. lia.
Qed.
Theorem price_ceiling k u :
 let d:=lowD k 3 in let r:=due k 0%nat in let h:=wideMarker d r u in
 (6<=k)%nat -> (0<h)%nat -> valueAt d r u h<=4*AP (upperP k).
Proof.
 intros d r h K H. pose proof (proj1 (bottom_ready k K)) as V.
 destruct (usable d r u V) as (J & _ & B). fold h in J,B.
 pose proof (Nat.Div0.mul_div_le u 2).
 specialize (B (h-1)%nat ltac:(lia)).
 pose proof (floor_root k (u-1) (h-1) K ltac:(lia)) as L. fold d r in L.
 pose proof (mark_across d r u (h-1) (proj1 V) ltac:(lia)) as E.
 replace (S (h-1)) with h in E by lia.
 change (dlo d<=valueAt d r u (h-1)<=AP (upperP k)) in B. lia.
Qed.
End lin3e717_cap.

Module lin3e717_gap.
Import lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e39_inst lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist
 lin3e573_order lin3e671_law lin3e714_train lin3e717_digits lin3b1_jump lin3e717_space.
Local Open Scope Z_scope.
Local Opaque rootDate valueAt lin3e93_sweep.p4 kap2K.
Lemma gap_multiple k x :
 (6<=k)%nat -> (clearanceExp k<=upperP k)%nat ->
 (exists w,x-c2z k=w*4^Z.of_nat (clearanceExp k)) ->
 exists z,z<>0 /\ 3*(tollL (upperP k)-x)=z*4^Z.of_nat (clearanceExp k)+correction k.
Proof.
 intros K L [w W]. set (P:=upperP k) in *.
 destruct (pow4_div (clearanceExp k) P L) as [b B].
 pose proof (L_A P (regPL k 1 ltac:(lia))) as G.
 unfold tollL. rewrite (UK_R P (regPL k 1 ltac:(lia))).
 exists (32*b-3*w).
 assert (E:3*(8*Z.of_N (LpN P)-3*Z.of_nat P-4-x)=
   (32*b-3*w)*4^Z.of_nat (clearanceExp k)+correction k).
 { unfold correction. fold P. rewrite Z.mul_sub_distr_r,<-!Z.mul_assoc. lia. }
 split;[|exact E]. intro N. rewrite N,Z.mul_0_l in E. unfold correction in E. lia.
Qed.
Theorem root_clearance k u j y :
 let P:=upperP k in let x:=valueAt (lowD k 3) (due k 0%nat) u j in
 (6<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat -> (y<=limit P)%nat ->
 64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Proof.
 intros P x K U J Y.
 destruct (gap_multiple k x K (proj2 (proj2 (room_digits k u j K U J)))
    (root_digits k u j K U J)) as (z & N & E).
 destruct (gap_scale k y K Y) as [A B]. fold P in E. pose proof (BQ_ge y).
 set (M:=4^Z.of_nat (clearanceExp k)) in *.
 destruct (Z_lt_ge_dec z 0);[left|right].
 - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(lia) ltac:(lia)). lia.
 - pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e717_gap.

Module lin3e717_paid.
Import lin3e20_zone lin3e38_lvl lin3e38_sz lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order
 lin3e669_origin lin3e671_law lin3e714_train lin3e0_fastphi lin3e108_end lin3e105_skel lin3e659_bound lin3e664_prefix lin3e675_drop lin3e715_saved
 lin3e717_gap lin3e717_cap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque rootDate valueAt p4 lin3e38_k2.kap2K wideMarker.
Definition endBounds P y g :=
 BQ y<=Z.of_N g<=64*p4 P /\ rN g=3%nat.
Lemma toll_digit k : (6<=k)%nat -> tollL (upperP k) mod 4=0.
Proof.
 intro K. unfold tollL. rewrite (UK_R (upperP k) (regPL k 1 ltac:(lia))).
 unfold upperP,Pnx. lia.
Qed.
Lemma end_form P y g :
 BQ y<=g<=64*p4 P -> g mod 4=3 -> endBounds P y (Z.to_N g).
Proof.
 intros G D. pose proof (BQ_ge y). split;[lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4. lia.
Qed.
Theorem paid_end k u y :
 let d:=lowD k 3 in let r:=due k 0%nat in let h:=wideMarker d r u in
 let P:=upperP k in let x:=valueAt d r u h in
 (6<=k)%nat -> (rootDate k<=u)%nat -> (0<h)%nat -> (y<=limit P)%nat ->
 tollL P<=x -> endBounds P y (Z.to_N (x-tollL P)).
Proof.
 intros d r h P x K U J Y A.
 pose proof (proj1 (usable d r u (proj1 (bottom_ready k K)))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (root_clearance k u h y K U ltac:(apply Nat.div_le_lower_bound;lia) Y) as D.
 fold d r x P in D. pose proof (BQ_ge y).
 apply end_form.
 - pose proof (price_ceiling k u K J) as V. fold d r h P x in V.
   pose proof (regPL k 1 ltac:(lia)) as L. change (RegSz P) in L.
   rewrite (AP_R _ L) in V. pose proof (L_A P L). unfold tollL.
   rewrite (UK_R P L),p4_eq. split;[unfold tollL in D,A;rewrite (UK_R P L) in D,A;lia|lia].
 - pose proof (marker_digit k u h K ltac:(lia)) as E. fold d r x in E.
   pose proof (toll_digit k K) as F. fold P in F. lia.
Qed.
Theorem lean_middle k u y K :
 let d:=lowD k 3 in let r:=due k 0%nat in let h:=wideMarker d r u in
 let P:=upperP k in let x:=valueAt d r u h in let D:=tollL P-x in
 (6<=k)%nat -> (rootDate k<=u)%nat -> (y<=limit P)%nat ->
 x<tollL P -> dropAt d x K -> BQ y<=Z.of_N (6*LpF K).
Proof.
 intros d r h P x D A U Y E (J & G & _).
 pose proof (proj1 (usable d r u (proj1 (bottom_ready k A)))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (root_clearance k u h y A U ltac:(apply Nat.div_le_lower_bound;lia) Y) as L.
 fold d r x P in L. pose proof (BQ_ge y).
 rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
 change (0<=UKg K-(UKg P-x)) in G.
 rewrite (UKg_gen _ (proj1 J)),UKg_C in G. fold (tollL P) in G. lia.
Qed.
End lin3e717_paid.

Module lin3e717_lean.
Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e38_sz lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e665_align
 lin3e669_origin lin3e671_law lin3e714_train lin3e717_digits lin3e657_gap lin3e659_bound lin3e664_prefix lin3e715_saved lin3e717_cap lin3e707_cost
 lin3e717_paid lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque rootDate valueAt p4 lin3e38_k2.kap2K wideMarker.
Lemma lean_cost P x z :
 RegSz P -> AP P<x<tollL P -> 0<=3*z<=x ->
 let D:=tollL P-x in let g:=KR P+4-3*z in
 0<=g /\ 0<=3*D+12<=64*p4 P /\ p4 P<=g-4*D-12<=64*p4 P.
Proof.
 intros A H V D g. unfold g,D,tollL in *. rewrite (AP_R _ A),(UK_R _ A) in H.
 rewrite (KR_R _ A),(UK_R _ A),p4_eq.
 pose proof (L_A _ A). pose proof (n_A _ A). pose proof (A_big _ A). lia.
Qed.
Lemma lean_old k u j :
 let d:=lowD k 3 in let r:=due k 0%nat in
 let x:=valueAt d r u j in let z:=valueAt d r (u-1) j in
 (7<=k)%nat -> (j<u)%nat -> 0<=3*z<=x.
Proof.
 intros d r x z K J.
 pose proof (floor_root k (u-1) j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as Z. fold d r z in Z.
 destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V (A & B & _)].
 pose proof (aged_mark d r (u-1) j (proj1 V) ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. fold x z in E. fold d in A,B. nia.
Qed.
Theorem lean_end_bounds k u y :
 let d:=lowD k 3 in let r:=due k 0%nat in let h:=wideMarker d r u in
 let P:=upperP k in let x:=valueAt d r u h in let D:=tollL P-x in
 let g:=Z.of_N (gapAt d r u h)-4*D-12 in
 (7<=k)%nat -> (rootDate k<=u)%nat -> (y<=limit P)%nat ->
 AP P<x<tollL P ->
 0<=3*D+12<=64*p4 P /\ endBounds P y (Z.to_N g).
Proof.
 intros d r h P x D g K U Y H.
 pose proof (proj1 (usable d r u (proj1 (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K))))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (room_digits k u h (PeanoNat.Nat.lt_le_incl _ _ K) U ltac:(apply Nat.div_le_lower_bound;lia))) as Age.
 unfold clearanceExp in Age.
 pose proof (regPL k 1 ltac:(lia)) as L. change (RegSz P) in L.
 destruct (lean_cost P x _ L H (lean_old k u h K ltac:(lia))) as (Positive & T & G).
 split;[exact T|].
 fold d r D in G,Positive. set (z:=valueAt d r (u-1) h) in *.
 assert (E:g=KR P+4-3*z-4*D-12).
 { unfold g,gapAt. change (Z.of_N (Z.to_N (KR P+4-3*z))-4*D-12=KR P+4-3*z-4*D-12).
   rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (small_cost P y ltac:(pose proof (proj1 L);lia) Y).
   fold D in G. lia.
 - pose proof (marker_digit k (u-1) h (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as Digit. fold d r z in Digit.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);unfold P,upperP,Pnx;lia).
   lia.
Qed.
End lin3e717_lean.

Module lin3e718_object.
Import Individual62 lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e107_cfold lin3e111_item lin3e123_chk lin3e331_unit
 lin3e608_fold lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e714_unit lin3e715_saved lin3e715_pass lin3e717_paid lin3e96_ind
 lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma view_unit gs p g R :
 1<=p -> den (trailRuns gs (runsA p (Some g) R)) 0inf =
 objsV [OA (gs++dtsN p) g] (den R 0inf).
Proof.
 intro H. rewrite trailRuns_den.
 pose proof (packed_unit gs p g R H) as E. unfold packA in E. cbn [toS itemsV] in E.
 rewrite combined,explicit_gaps,unit_expand in E by exact H. exact E.
Qed.
End lin3e718_object.

Module lin3e722_price.
Import Individual62 lin3e223_place lin3e504_hist lin3e669_origin lin3e715_saved lin3e259_index lin3e546_gate lin3e548_cut lin3e504_update lin3e38_fin
 lin3e546_band lin3e717_cap lin3e505_pay lin3e557_fields lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e27_geo.lam2 lin3h15_e505_pay.exitPay finalCall.
Definition earlyPrice P x := (0<=x /\ 4*x<=4^Z.of_nat P /\ x mod 4=3)%Z.
Lemma earlier k C v :
 6<=k -> lin3e548_cut.firstOver k C -> 2<=v -> v<C ->
 earlyPrice (upperP k) (exitPay k v (markerAt 2 v)).
Proof.
 intros K F L U.
 assert (J:markerAt 2 v<v) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)).
 split;[apply floor_root;lia|]. split;[|apply marker_digit;lia].
 rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
 pose proof (proj1 (limit_iff k v ltac:(lia)) (proj1 F v U)) as H.
 unfold lin3h17_e546_band.fitsLast,M2K in H. unfold upperP. lia.
Qed.
Local Transparent finalCall.
Lemma last_dates C :
 let d:=rootAge (S (finalCall C)) in
 12<=C -> C mod 4=3 -> 2<=d /\ C=2*d+3.
Proof.
 intros d L H. unfold d,rootAge,finalCall.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Theorem three_prices k C :
 let d:=rootAge (S (finalCall C)) in let P:=upperP k in
 6<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 earlyPrice P (exitPay k (2*d) d) /\ earlyPrice P (exitPay k (2*d+1) (S d)) /\
 earlyPrice P (exitPay k (2*d+2) (S d)).
Proof.
 intros d P K F L H. destruct (last_dates C L H) as [A E]. fold d in A,E.
 pose proof (earlier k C (2*d) K F ltac:(lia) ltac:(lia)) as X.
 pose proof (earlier k C (2*d+1) K F ltac:(lia) ltac:(lia)) as Y.
 pose proof (earlier k C (2*d+2) K F ltac:(lia) ltac:(lia)) as Z0.
 replace (markerAt 2 (2*d)) with d in X by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=1);lia).
 replace (markerAt 2 (2*d+1)) with (S d) in Y by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=0);lia).
 replace (markerAt 2 (2*d+2)) with (S d) in Z0 by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=1);lia).
 exact (conj X (conj Y Z0)).
Qed.
End lin3e722_price.

Module lin3e722_place.
Import Individual62 lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e38_sz lin3e105_skel lin3e223_place lin3e227_upper lin3e548_cut lin3e507_seq
 lin3e668_law lin3e720_law lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price lin3e722_gap lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e27_geo.lam2 lin3h15_e505_pay.exitPay finalCall p4.
Definition priceA P g := p4 P<=Z.of_N g<=p4 (Pnx P) /\ rN g=1%nat.
Lemma good_fee P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 priceA P (Z.to_N (gz G+4*c-KR P-tollL P)).
Proof.
 intros R D (B & U & Digit) (C & V & _) G.
 pose proof (proj1 R) as L.
 pose proof (paid_band _ _ _ _ b c (A_big P L) (L_A _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (og_full P R) B U C V) as [J H].
 pose proof (og_digit P R D) as E.
 pose proof (paid_space P ltac:(pose proof (proj1 L);lia)) as T.
 pose proof (A_big P L).
 unfold priceA,gz,tollL. rewrite (KR_R _ L),(UK_R _ L). unfold G. rewrite (Z2N.id _ J).
 rewrite p4_eq in T|-*. split;[lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
 apply Nat.mod_divide in D;[|lia]. destruct D as [z D].
 pose proof (f_equal Z.of_nat D) as F. rewrite Nat2Z.inj_mul in F.
 change (Z.of_nat 4) with 4 in F. lia.
Qed.
Theorem placement k C :
 (6<=k)%nat -> lin3e548_cut.firstOver k C -> (12<=C)%nat -> (C mod 4=3)%nat ->
 priceA (upperP k) (placed k (S (finalCall C))).
Proof.
 intros K F L H. destruct (three_prices k C K F L H) as (_ & B & D).
 unfold placed,lin3h16_e507_seq.fee. apply good_fee.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2)%nat. unfold upperP,Pnx. lia.
 - exact B.
 - exact D.
Qed.
End lin3e722_place.

Module lin3e727_object.
Import Individual62 lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e107_cfold lin3e331_unit lin3e608_fold lin3e707_cost
 lin3e714_step lin3e714_train lin3e714_unit lin3e715_saved lin3e715_pass lin3e717_paid lin3e718_object lin3e96_ind lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma close_unit r f P y a s gs g hs :
 (1<=r)%Z -> 128<=P -> 64<=y -> y+3+length hs<=limit P ->
 0<length hs -> Forall (taggedGap P) hs ->
 vtrain s gs=Some a -> funding r f P y 2 a -> endBounds P y g ->
 exists u d,vobj s (OA gs g)=Some u /\ vtrain u hs=Some d /\
 funding r false P (y+2+length hs) 3 d.
Proof.
 intros R L Q U J G E F ([A B] & T).
 assert (S0:=small_cost P y L ltac:(unfold limit in U;lia)).
 destruct f.
 - destruct (bank_end r (p4 P) K1 0 y a g KE 1 (2+y) R S0 (big_price _ L) Q
     ltac:(discriminate) F A B eq_refl) as (u & V & M).
   rewrite T in M. replace (2+y) with (y+2) in M by lia.
   destruct (same_phase r P hs R L G (y+2) u ltac:(lia) ltac:(lia) M) as (d & D & H).
   exists u,d. cbn [vobj]. rewrite E. exact (conj V (conj D H)).
 - destruct (bank_end r (p4 P) KE 1 y a g KV 1 (3+y) R S0 (big_price _ L) Q
     ltac:(discriminate) F A B eq_refl) as (u & V & M).
   rewrite T in M. replace (3+y) with (y+3) in M by lia.
   destruct G as [|g0 hs C D];cbn [length] in *;[lia|].
   destruct (rejoin r P (y+3) u g0 R L ltac:(lia) M C) as (w & W & I).
   destruct (same_phase r P hs R L D (y+3) w ltac:(lia) ltac:(lia) I) as (d & Z0 & H).
   exists u,d. cbn [vobj vtrain]. rewrite E,W.
   replace (y+2+S (length hs)) with (y+3+length hs) by lia. exact (conj V (conj Z0 H)).
Qed.
End lin3e727_object.

Module lin3e731_render.
Import Individual62 lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e77_real lin3e17_ret lin3e126_foldz lin3e131_foldw lin3e136_foldv
 lin3e718_object.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition asItem o := VW (WO (ZO o)).
Definition Aword p g := asItem (OA (match p with 0=>[6%N] | _=>dtsN p end) g).
Definition Bword p g := asItem (OB (2*p+3) g).
Lemma Aword_exact p g R :
 den (runsA p (Some g) R) 0inf=itemV (Aword p g) (den R 0inf).
Proof.
 destruct p as [|p];[reflexivity|]. exact (view_unit [] (S p) g R ltac:(lia)).
Qed.
End lin3e731_render.

Module lin3e787_after.
Import Individual62 lin3r_rules lin3e115_entry lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_cycle
 lin3e223_place lin3e223_token lin3e368_origin lin3e369_cycle lin3e36_res lin3e36_resK lin3e221_place lin3e222_child lin3e222_five lin3e222_pair
 lin3e448_cross lin3e220_choice lin3e700_cross lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Definition afterFirst n irr k t W l r mode dst :=
 let ka:=level n in let N:=cntA (S n) irr in let i:=firstIndex irr k in
 let g:=cycleRear ka i t W in let rest:=olderGap ka g r in
 let funded:=(p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z in
 match mode with
 | CrossOne=>False
 | CrossTwo=>slot n irr (S k) (S t) (Placed W) l r dst
 | MergeTwo=>arrival_data ka (i+2) (S t) /\
   dst=before_merge ka (i+2) (S t) W (restAt ka irr N (S (S k)) l) r
 | CrossThree=>funded /\ slot n irr (S (S k)) (S t)
    (Returned (countM ka (i+2) (S (2+t)))) l rest dst
 | CrossFour=>funded /\ slot n irr (S (S (S k))) (S (S t)) (Placed (produced ka i t)) l rest dst
 | MergeFour=>funded /\ arrival_data ka (i+6) (S (S t)) /\ dst=fourthArrival n irr k i t l r g
 end.
Theorem run_after_first n irr k nn t W l r c mode :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 i0K ka+2<=i -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 stopSpec ka i t mode -> enables ka i t -> (2*p4 (upperP ka)<=Z.of_nat W)%Z ->
 slot n irr (S k) (S t) (Placed W) l r c ->
 exists dst,c -[tm]->* dst /\ afterFirst n irr k t W l r mode dst.
Proof.
 intros ka N b i I J F Y Test Enabled R H.
 set (z:=upperP ka). set (g:=cycleRear ka i t W). set (w:=produced ka i t).
 assert (U:S (S (sizeM ka))<=z).
 { unfold z. rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct mode.
 - exfalso. exact (Test Enabled).
 - exists c. split;[apply evstep_refl|exact H].
 - assert (E:firstIndex irr (S k)=i+2) by (unfold i,firstIndex;lia).
   assert (D:enables ka (firstIndex irr (S k)) (S t)) by (rewrite E;exact (proj1 (proj2 Test))).
   destruct (cross_placed n irr (S k) _ _ _ _ _ nn ltac:(fold N;unfold fourMore in J;lia)
     F ltac:(fold ka;unfold b,pairBase in *;lia) D H) as (Z & Run).
   rewrite E in Z,Run. eexists. split;[exact (progress_evstep _ _ _ Run)|exact (conj Z eq_refl)].
 - destruct Test as (_ & B & _).
   assert (K:3<=ka) by (unfold ka,level;lia).
   destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
   destruct (pay_bound ka z g K U V) as (Pay & Bound).
   unfold fourMore in J.
   assert (L1:i6K ka (pairBase ka irr (S k))=i+2) by (unfold i6K,pairBase,i,firstIndex in *;lia).
   assert (I1:i0K ka+2<=firstIndex irr (S k)) by (unfold i,firstIndex in *;lia).
   pose proof (unpack n irr (S k) _ _ _ _ _ ltac:(fold N;lia) H) as H0.
   rewrite <-L1 in B,O.
   destruct (complete_merge ka nn (pairBase ka irr (S k)) (S t) _ _ _ _ K F
    ltac:(unfold b,pairBase,i6K in *;lia) B O H0) as (_ & _ & x & P & State1).
   rewrite L1 in State1.
   pose proof (pack n irr (S k) _ _ l _ _ I1 ltac:(fold N;lia) State1) as S1.
   exists x. exact (conj (progress_evstep _ _ _ P) (conj Bound S1)).
 - destruct Test as (_ & B & C & _).
 assert (K:3<=ka) by (unfold ka,level;lia).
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
   replace (2*(S (S k)-k)) with 4 in L2 by lia.
   replace (2*(S (S (S k))-k)) with 6 in L3 by lia.
   pose proof (unpack n irr (S k) _ _ _ _ _ ltac:(fold N;lia) H) as H0.
   rewrite <-L1 in B,O.
   destruct (complete_merge ka nn (pairBase ka irr (S k)) (S t) _ _ _ _ K F ltac:(lia) B O H0) as (_ & _ & x & P & State1).
   rewrite L1 in State1.
   pose proof (pack n irr (S k) _ _ l _ _ I1 ltac:(fold N;lia) State1) as S1.
   pose proof (unpack n irr (S (S k)) _ _ _ _ _ ltac:(fold N;lia) S1) as H1.
   rewrite <-L2 in C.
   destruct (placement ka nn (pairBase ka irr (S (S k))) (S t) _ _ _ _ K F ltac:(lia) C H1) as (_ & y & Q & State2).
   rewrite L2 in State2. fold w in State2.
   pose proof (pack n irr (S (S k)) _ _ l _ _ I2 ltac:(fold N;lia) State2) as S2.
   exists y. exact (conj (progress_evstep _ _ _ (progress_trans _ _ _ _ P Q)) (conj Bound S2)).
 - destruct (finish_partial n irr k nn t W l r c z I J F Y Test U R H) as (Bound & Z & Run).
   eexists. exact (conj (progress_evstep _ _ _ Run) (conj Bound (conj Z eq_refl))).
Qed.
End lin3e787_after.

Module lin3f16_older.
Import lin3e35_kap lin3e714_reserve lin3e714_train lin3e715_saved lin3e659_bound lin3e653_find lin3e699_guard lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_pin.measured previousGaps.
Lemma tagged_train r P j h gs :
 (1<=r)%Z -> 128<=P -> j<>KV -> Forall (taggedGap P) gs ->
 forall q s,64<=q -> q+length gs<=limit P ->
 margin r (p4 P) j h q 3 s ->
 exists d,vtrain s gs=Some d /\ margin r (p4 P) j h (q+length gs) 3 d.
Proof.
 intros R L J G. induction G as [|g gs [X T] H IH];intros q s Q U F;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (scale_marker r P j h q 3 s g R L ltac:(lia) J F X)
     as (u & E & V). rewrite T in V.
   cbn [vtrain]. rewrite E. replace (q+S (length gs)) with (S q+length gs) by lia.
   exact (IH (S q) u ltac:(lia) ltac:(lia) V).
Qed.
Lemma older_count k q : 7<=k -> length (previousGaps k q)<=q/2.
Proof.
 intro K. rewrite (proj1 (saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K))). unfold wideMarker.
 exact (proj1 (boundary_spec _ (q/2))).
Qed.
Lemma last_small k : lastTurn k<=P0K k.
Proof. unfold lastTurn. exact (proj1 (boundary_spec _ (P0K k))). Qed.
Local Opaque lastTurn.
End lin3f16_older.

Module lin3f17_row.
Import Individual62 lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e715_saved
 lin3e717_paid lin3f16_older lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Definition rowK (f:bool) := if f then K1 else KE.
Definition rowH (f:bool) := if f then 1 else 0.
Definition rowAt mg P f q b := margin mg (p4 P) (rowK f) (rowH f) q b.
Lemma rowK_ok f : rowK f<>KV.
Proof. destruct f;discriminate. Qed.
Lemma rejoin_h r P h q s g :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P ->
 margin r (p4 P) KV h q 3 s -> taggedGap P g ->
 exists d,vmk s g=Some d /\ margin r (p4 P) KE h q 3 d.
Proof.
 intros R L (Q & U) F ((A & B) & T).
 pose proof (big_price P L) as Y. pose proof (small_cost P q L U) as D.
 destruct (bounds _ _ _ _ _ _ _ R Y D F) as (m & M & H & C).
 destruct F as (F & _). destruct s as [[[j hd] p] I].
 pose proof F as (-> & _ & -> & E).
 assert (J:bres I=3) by (unfold bokP in E;lia).
 destruct (vmk_mgR KV hd q I g m ltac:(lia) M H
     ltac:(rewrite J;change (BQ q<=Z.of_N g)%Z;lia)) as (d & X & V & W).
 exists d. split;[exact X|]. split.
 - eapply vmk_sk;[exact X|exact F|]. rewrite T. reflexivity.
 - eexists. split;[exact V|]. rewrite J in W |- *.
   change (2*zl d=2*zl (KV,hd,q,I))%Z in W.
   change (lin3xs6_rel.dn r*zl (KV,hd,q,I)<=lin3xs6_rel.nu r*(m-256*p4 P))%Z in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*p4 P))%Z.
   lin3xs6_rel.resc.
Qed.
Lemma row_unit mg P f s a gs g hs y :
 (1<=mg)%Z -> 128<=P -> 64<=y -> y+3+length hs<=limit P -> 0<length hs ->
 Forall (taggedGap P) hs -> endBounds P y g ->
 vtrain s gs=Some a -> rowAt mg P f y 2 a ->
 exists u d,vobj s (OA gs g)=Some u /\ vtrain u hs=Some d /\
  rowAt mg P false (y+3+length hs-(if f then 0 else 1)) 3 d.
Proof.
 intros R L Q U N T ([A B] & Rs) E H. unfold rowAt in *.
 assert (U0:y<=limit P) by lia.
 destruct f;cbn [rowK rowH] in *.
 - destruct (bank_end mg (p4 P) K1 1 y a g KE 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V.
   destruct (tagged_train mg P KE 0 hs R L ltac:(discriminate) T (3+y) u ltac:(lia) ltac:(lia) V)
     as (d & X & W).
   exists u,d. cbn [vobj]. rewrite E. split;[exact F|]. split;[exact X|].
   replace (y+3+length hs-0) with (3+y+length hs) by lia. exact W.
 - destruct (bank_end mg (p4 P) KE 0 y a g KV 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V.
   destruct T as [|g0 hs G0 T];cbn [length] in *;[lia|].
   destruct (rejoin_h mg P 0 (3+y) u g0 R L ltac:(lia) V G0) as (v & X0 & V0).
   destruct (tagged_train mg P KE 0 hs R L ltac:(discriminate) T (3+y) v ltac:(lia) ltac:(lia) V0)
     as (d & X & W).
   exists u,d. cbn [vobj vtrain]. rewrite E,X0. split;[exact F|]. split;[exact X|].
   replace (y+3+S (length hs)-1) with (3+y+length hs) by lia. exact W.
Qed.
End lin3f17_row.

Module lin3f23_slots.
Import lin3e41_tow lin3e259_index lin3e504_hist lin3e505_pay lin3e548_cut lin3e668_law lin3e720_law lin3e534_land lin3e223_place lin3e257_gate
 lin3e257_measured lin3e27_merge lin3e9_unit lin3e257_budget lin3e257_forget lin3e288_reserve lin3e505_step lin3e551_gap lin3e557_fields lin3e720_land
 lin3e722_price.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition largeGap k u :=
 let d:=rootAge u in let P:=upperP k in
 Z.to_N ((128*4^Z.of_nat P+1)*exitPay k (2*d+1) (S d)+OGc (S P) (KR P) true)%Z.
Lemma two_updates ka q v : 6<=ka ->
 snd (atR (lowD ka 3) 2 (lin3e504_hist.due ka q,v))=advance ka (S q) (advance ka q v).
Proof.
 intro K. unfold lin3h15_e505_step.advance. rewrite !lin3e504_hist.due_step by exact K. reflexivity.
Qed.
Lemma two_slots f a b d G :
 localNext f b (localNext f a (d,G,None,None)) =
 (S d,Z.to_N ((128*4^Z.of_nat (dP f)+1)*outR f b (S d)+OGc (S (dP f)) (KR (dP f)) true)%Z,None,
   Some (save (dP f) G (outR f a d) (outR f b (S d)))).
Proof. reflexivity. Qed.
Theorem second_phase k C :
 let u:=S (finalCall C) in
 6<=k -> 12<=C -> C mod 4=2 ->
 slots k C=(S (rootAge u),largeGap k u,None,Some (lin3e720_law.merged k u)).
Proof.
 intros u K L H. unfold slots. rewrite tail_phase,H by exact L. fold u.
 unfold launch. rewrite two_updates by exact K.
 rewrite (proj1 (markers_four (S (S u)))).
 set (d:=rootAge u).
 replace (4*S (S u)) with (2*d) by (unfold d,rootAge;lia).
 replace (S (2*d)) with (2*d+1) by lia.
 unfold lin3h15_e505_step.advance. rewrite two_slots. unfold largeGap,lin3e720_law.merged,lin3h15_e505_pay.exitPay. reflexivity.
Qed.
Lemma second_dates C :
 let d:=rootAge (S (finalCall C)) in
 12<=C -> C mod 4=2 -> 2<=d /\ C=2*d+2.
Proof.
 intros d L H. unfold d,rootAge,finalCall.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Theorem two_prices k C :
 let d:=rootAge (S (finalCall C)) in let P:=upperP k in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=2 ->
 earlyPrice P (exitPay k (2*d) d) /\ earlyPrice P (exitPay k (2*d+1) (S d)).
Proof.
 intros d P K F L H. destruct (second_dates C L H) as [A E]. fold d in A,E.
 pose proof (earlier k C (2*d) (PeanoNat.Nat.lt_le_incl _ _ K) F ltac:(lia) ltac:(lia)) as X.
 pose proof (earlier k C (2*d+1) (PeanoNat.Nat.lt_le_incl _ _ K) F ltac:(lia) ltac:(lia)) as Y.
 replace (markerAt 2 (2*d)) with d in X by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=1);lia).
 replace (markerAt 2 (2*d+1)) with (S d) in Y by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=0);lia).
 exact (conj X Y).
Qed.
End lin3f23_slots.
