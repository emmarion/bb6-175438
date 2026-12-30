(* 35 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c6_to_z09_h2 d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e107_to_e472_return e112_to_e216_room e126_to_e133_vlife
 e126_to_e402_gate e131_to_f79_base e136_to_e608_balance e137_to_e293_walk e138_to_e612_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size
 e206_to_e618_low e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e22_to_e57_ev e237_to_xx0_contact e252_to_e620_drop e270_to_e615_leaf e27_to_e38_up
 e306_to_e534_residue e311_to_e525_entry e37_to_e127_toti e39_to_w48_pow e488_to_e607_rise e494_to_h10_route e50_to_e87_run e52_to_e52_e2 e53_to_e231_rear
 e59_to_f07_parent e74_to_e96_ind e77_to_e98_inst e84_to_e734_frozen e93_to_e191_boundary e98_frz0_to_wake e9_to_e16_pi r_to_t_count.
From L3 Require lin3h102_rows.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e612_all.
Import lin3e605_split lin3e197_span lin3c3_marker lin3e51_wakef lin3e52_even lin3e611_train.
Section Far. Context {ic:lin3e476_step.Far}.
Definition exitRear (bare:bool) j e rho :=
 if (if ic then bare else false) then lin3h102_rows.iceRear (j-1) e rho else
 let h:=S (farSize bare j+S e) in
 if Nat.eqb rho (if bare then 0 else 1) then
   (S h, mk6 *> lin3e197_span.behind h 0 0inf)
 else if bare then
   let u:=if Nat.eqb rho 1 then j-2 else j-1 in
   (u,lin3e52_even.fzV (endSize e u) 0inf)
 else (h,fzB h 0inf).
End Far.
End lin3e612_all.

Module lin3e611_tail.
Import lin3w_wipe lin3r_round lin3e52_even.
Definition behindV y l v := lin3w_wipe.CHr l [] (repeat Tp (S v)) (lin3e52_even.fzV y 0inf).
End lin3e611_tail.

Module lin3e613_leaf.
Import lin3r_rules lin3e476_step.
Definition paySize u rho := if Nat.eqb rho 1 then u-2 else u-1.
End lin3e613_leaf.

Module lin3e609_leaf.
Import lin3r_rules lin3e476_step.
Definition deathCase (bare:bool) b := b mod 4=if bare then 0 else 1.
End lin3e609_leaf.

Module lin3e620_death.
Import lin3r_rules lin3e197_span lin3e213_train lin3e233_mark lin3e233_train lin3e242_fall lin3e366_train lin3e401_scale lin3e402_end lin3e403_walk lin3k_phi
 lin3w_wipe lin3e609_death lin3e605_split lin3e476_step lin3e96_ind lin3e93_sweep lin3e609_leaf lin3e620_drop lin3e620_ceil.
Theorem death_token bare u q e b c l I j :
 let p:=farSize bare u in let z:=sizeD q (e-2) in let y:=p+S z in
 scales3 q (e-2) -> 2<=u -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> deathCase bare b ->
 fundedDrop q e b (right_at bare u) c l I j ->
 exists X, c -[tm]->+ exit4 (S y) l X 0 0inf /\ 3<=X /\
 (p4 (S (S y))<=Z.of_nat X-2 /\ Z.of_nat X<=128*p4 y)%Z.
Proof.
 intros p z y Scale U Far Top Case (Cap & Mid & Before).
 unfold deathCase in Case. destruct bare.
 - destruct Before as (W & g & n & R & L & Eq). cbn [lin3e107_cfold.clS] in L.
   pose proof (enough_train _ _ _ _ _ Scale Mid Far Top) as V.
   pose proof (paid_ceiling _ _ _ _ _ Scale Far Cap Top) as D. fold z y in D.
   destruct (zero_death z p _ W _ l n Far V (eq_trans (crossed_residue _ _ _) Case) R
     ltac:(fold y;lia)) as (X & Run & Price).
   fold y in Price,Run.
   exists X. split.
   + rewrite Eq. unfold died in Run. unfold exit4,lin3w_wipe.CHr,lin3e197_span.behind.
     replace (S y-1) with y by lia. exact Run.
   + split;[pose proof (four_pos (S (S y)));lia|exact Price].
 - change (right_at false u) with (farS (FarO u)) in Before.
   replace (FarO u) with (FarO (S (S p))) in Before by (unfold p,farSize;f_equal;lia).
   destruct (costed q e p _ b _ l c Scale Far Top Mid Before) as (dst & Path & Out).
   destruct (paid_return _ _ _ _ _ _ _ _ Scale Mid Far Top Cap Case Out)
     as (X & -> & B & Low & High).
   exists X. refine (conj Path (conj B (conj Low _))). fold z y in High. pose proof (four_pos y). rewrite fourS in High. lia.
Qed.
End lin3e620_death.

Module lin3e620_marker.
(* the amount paid at the marker, with its class mod 4 *)
Import lin3r_rules lin3e213_train lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e402_end lin3e403_walk lin3b1_jump lin3t_round lin3e605_split
 lin3e476_step lin3e96_ind lin3e402_gate lin3e402_band lin3e610_bound lin3e17_val lin3e107_cfold lin3e116_abs lin3e401_first lin3e38_lvk
 lin3e620_ceil lin3e93_sweep.
Theorem marker_class u q e b src l I j :
 let p:=farSize false u in let z:=sizeD q (e-2) in let y:=p+S z in
 scales3 q (e-2) -> 2<=u -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> b mod 4<>1 ->
 (Z.of_nat j<=8*p4 q)%Z -> lin3e233_middle.middle q I ->
 before_drop q (e-2) I j l b (right_at false u) src ->
 exists v, src -[tm]->+ frozen y l (S v) /\ 1<=v /\
 (p4 (S y)<=Z.of_nat v<=128*p4 y)%Z /\ (Z.of_nat v mod 4=(Z.of_nat j+Z.of_nat b+3) mod 4)%Z.
Proof.
 intros p z y Scale U Size Top M Cap Mid Before.
 change (right_at false u) with (farS (FarO u)) in Before.
 replace (FarO u) with (FarO (S (S p))) in Before by (unfold p,farSize;f_equal;lia).
 destruct (costed q e p _ b _ l src Scale Size Top Mid Before) as (dst & Path & Out).
 unfold paid_out in Out. cbv zeta in Out. fold z y in Out.
 rewrite (proj2 (Nat.eqb_neq _ _) M) in Out.
 pose proof (tail_top z p _ (proj1 Size) (cross_top _ _ _ b Scale Mid)
   ltac:(rewrite crossed_residue;exact M)) as T.
 change (p+S z) with y in T.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E.
 pose proof (proj1 (train_band _ _ _ (proj1 Size) E)) as L.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D.
 fold z y in D. pose proof (four_pos p). pose proof (four_pos y).
 assert (T0:(0<=trv p (pairV z p (valueD (e-2) I-Z.of_nat b)))%Z) by exact (Z.le_trans _ _ _ (Z.mul_nonneg_nonneg 4 _ ltac:(lia) (Z.lt_le_incl _ _ (four_pos p))) L).
 pose proof (lin3e38_lvk.p4_lin y ltac:(unfold y;destruct Size;lia)) as L1. rewrite <-p4_eq in L1.
 destruct Out as (X & Eq & Pay). unfold evenEnd in Pay. change (tlen tE) with 0 in Pay.
 pose proof (lin3e213_train.mass_formula (S (S (e-2)))) as M1. pose proof (lin3e213_train.mass_formula (S (S p))) as M2. unfold trainMass in *.
 revert Eq Pay T T0 D L1 M1 M2 H0. rewrite (lin3e213_train.fourS y).
 generalize (trv p (pairV z p (valueD (e-2) I-Z.of_nat b))) (tlenN (dtsN (S (S (e-2))))) (tlenN (dtsN (S (S p)))) (p4 y).
 intros t a1 a2 f. intros Eq Pay T T0 D L1 M1 M2 H0.
 destruct X as [|v];[exfalso;clear - Pay T D L1;lia|]. exists v. rewrite <-Eq. split;[exact Path|].
 split;[clear - Pay T D L1;lia|]. split;[clear - Pay T T0 D L1;lia|]. clear - Pay M1 M2. lia.
Qed.
End lin3e620_marker.

Module lin3e613_gain.
Import lin3e216_room lin3e116_abs lin3e136_gap lin3e213_train lin3e214_end lin3e401_scale lin3e402_band lin3e611_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
(* B pays for the incoming register. The charged width of the whole
   frozen word suffices, regardless of how many steps its wake took. *)
Lemma live_price z x p J B :
 (64<=p)%nat -> (p<=x<=S p)%nat -> far_scale z x ->
 p4 z<=3*J /\ J+8*p4 p<=2*p4 z -> Z.of_nat B<=p4 (x+S z) ->
 let F:=64*trv p J+80 in
 p4 (S (S (p+z)))+12*Z.of_nat (endSize z p)<=F /\
 Z.of_nat (B+(8*lin3k_phi.Lp p+4*x+19))+F<=512*p4 (p+z).
Proof.
 intros P X (_ & U & L) (Lo & Hi) C F.
 pose proof (compare_p4 (6+p) z ltac:(lia)) as H.
 rewrite p4plus in H. change (p4 6) with 4096 in H.
 assert (D:1000*(Z.of_nat p+1)<=p4 p) by (pose proof (scale_square p ltac:(lia));nia).
 unfold F. split.
 - pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) H) as W.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) Lo) as V.
   pose proof (trv_formula p J) as T. ring_simplify in W. ring_simplify in V. ring_simplify in T.
   rewrite !fourS,p4plus. unfold endSize. lia.
 - pose proof (proj2 (scaled_interval z p J 2 ltac:(lia) ltac:(lia) Hi)).
   pose proof (compare_p4 p (p+z) ltac:(lia)).
   pose proof (compare_p4 (x+S z) (S (S (p+z))) ltac:(lia)) as W.
   pose proof (p4_Lp p) as A. rewrite fourS in A. rewrite !fourS in W. lia.
Qed.
End lin3e613_gain.

Module lin3e621_frozen.
Import lin3r_rules lin3e213_train lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e605_split lin3e476_step
 lin3e107_cfold lin3e116_abs lin3e136_fs lin3e611_train lin3e611_tail lin3e610_bound lin3e93_sweep lin3e620_ceil lin3e621_contact
 lin3e613_gain lin3e620_drop lin3e613_leaf.
Lemma sized_train u q e b c l I j :
 let p:=paySize u (b mod 4) in let z:=sizeD q (e-2) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z (farSize true u) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> b mod 4<>0 ->
 fundedDrop q e b (right_at true u) c l I j ->
 exists v,(p4 (S (S (p+z)))<=Z.of_nat v<=512*p4 (p+z))%Z /\
 c -[tm]->+ behindV (endSize z p) l v.
Proof.
 intros p z U Scale Size Top Case (Cap & M & W & g & n & R & L & Eq). cbn [lin3e107_cfold.clS] in L.
 set (x:=farSize true u) in *.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D. fold z in D.
 pose proof (enough_train _ _ _ _ _ Scale M Size Top) as E.
 pose proof (cross_top _ _ _ b Scale M) as H.
 assert (P:64<=p /\ p<=x<=S p).
 { unfold p,paySize,x,farSize. destruct (Nat.eqb (b mod 4) 1);lia. }
 destruct (positive_contact z x p _ (proj1 P) Size E H) as (a & J & Credit & Step).
 { rewrite crossed_residue. unfold p,paySize,x,farSize.
   pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). destruct (Nat.eqb_spec (b mod 4) 1);[left|right];lia. }
 destruct (live_price z x p J (n+cl KV [0] W+N.to_nat g) (proj1 P) (proj2 P) Size Credit ltac:(lia)) as (Low & High).
 pose proof (four_pos (S (S (p+z)))).
 assert (Y:3<=endSize z p) by (unfold endSize;lia).
 destruct (freeze_blank _ _ _ (endSize z p) (64*trv p J+80)%Z
    ltac:(lia) KV Step ltac:(lia) W _ R l [] n) as ([|v] & Path & Pay);
    cbn [lin3e136_frz.freeze_count isV clS] in Pay;[lia|].
 exists v. split;[split;lia|]. rewrite Eq. unfold bare_frozen in Path. rewrite zinf in Path. exact Path.
Qed.
End lin3e621_frozen.

Module lin3e621_exit.
Import lin3r_rules lin3e605_split lin3e476_step lin3e233_mark lin3e366_train lin3e401_scale lin3e233_train lin3e409_rows lin3b2_rle lin3c3_marker
 lin3e93_sweep lin3e59_chain lin3r_round lin3e53_q3 lin3e216_room lin3e612_all lin3e613_leaf lin3e620_drop lin3e620_marker lin3e620_death lin3e621_frozen
 lin3e25_body lin3w_wipe lin3e213_train.
Definition exitForm l v r dst :=
 (exists tail, r=mk6 *> tail /\ dst=lin3w_wipe.CHr l [2;v+2] [Tp] tail) \/
 dst=lin3w_wipe.CHr l [] (repeat Tp (S v)) r.
Definition exitBand u e v :=
 (p4 (u+e)<=Z.of_nat v<=512*p4 (u+e))%Z.
Lemma band_limit u e v i j :
 i<=u+e -> u+e<=j ->
 (p4 j<=Z.of_nat v<=512*p4 i)%Z -> exitBand u e v.
Proof.
 intros A B H. pose proof (compare_p4 _ _ A). pose proof (compare_p4 _ _ B).
 unfold exitBand. lia.
Qed.
Theorem all_payments bare u q e b c l I j :
 let z:=sizeD q (e-2) in let p:=farSize bare u in let r:=snd (exitRear bare u z (b mod 4)) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 fundedDrop q e b (right_at bare u) c l I j ->
 Fin r /\ exists v dst, exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 intros z p r U Scale Size Top D. unfold r,exitRear.
 destruct (Nat.eqb_spec (b mod 4) (if bare then 0 else 1)) as [Case|Case].
 - destruct (death_token bare u q e b c l I j Scale ltac:(lia) Size Top Case D)
    as (X & Path & Low & L & H).
   split;[apply finite_after|]. exists (X-2). eexists. split.
   + fold z p in L,H. pose proof (four_pos (p+S z)).
     apply (band_limit _ _ _ (p+S z) (S (S (p+S z))));try (unfold p,farSize;destruct bare;lia).
     rewrite Nat2Z.inj_sub by lia. lia.
   + split;[exact Path|]. left. eexists. split;[reflexivity|].
     replace (X-2+2) with X by lia. reflexivity.
 - destruct bare.
   + destruct (sized_train u q e b c l I j U Scale Size Top Case D) as (v & [L H] & Path).
     split;[apply lin3e53_q3.Fin_fzV|].
     exists v. eexists. split.
     * eapply band_limit;[| |exact (conj L H)];unfold paySize;destruct (Nat.eqb (b mod 4) 1);unfold z;lia.
     * split;[exact Path|]. right. reflexivity.
   + destruct D as (Cap & Mid & Before).
     destruct (marker_class u q e b c l I j Scale ltac:(lia) Size Top Case Cap Mid Before)
       as (v & Path & _ & (L & H) & _).
     split;[apply lin3e59_chain.Fin_fzB;exists (@nil run);reflexivity|].
     exists v. eexists. split.
     * fold z p in L,H. pose proof (four_pos (p+S z)).
       apply (band_limit _ _ _ (p+S z) (S (p+S z)));try (unfold p,farSize;lia). lia.
     * split;[exact Path|]. right. reflexivity.
Qed.
End lin3e621_exit.

Module lin3e625_shift.
(* A left-hand token contributes one more label. A right-hand token is
   already in the form consumed by shift_roomO. *)
Import List lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e526_path
 lin3h05_origin lin3e610_shift lin3e621_exit lin3e13_turn.
Theorem shift_exit o n Q s m Bs v Rt z c :
 let ka:=level n in
 roomAtO o n Q -> carryData ka (indexO o Q+8) (S (S (countO o Q))) s m -> ge2 Bs ->
 exitForm (ls (freeLeftO o n Q) (btoks Bs)) v (den Rt 0inf) c ->
 gapsR Bs ([S0]^^v *> den Rt 0inf)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst, c -[tm]->+ dst /\ freeAtO o n Rt (S Q) z dst.
Proof.
 intros ka Room Data Ge [(tail & E & ->)| ->] Gap.
 - rewrite E in Gap.
   apply (shift_tokenO o n Q s m Bs (v+2) tail Rt z Room Data Ge ltac:(lia)).
   replace (v+2-2) with v by lia. exact Gap.
 - apply (shift_roomO o n Q s m Bs (repeat Tp (S v)) _ Rt z Room Data Ge eq_refl).
   rewrite lin3e13_turn.rs_tl0_rep. exact Gap.
Qed.
End lin3e625_shift.

Module lin3h07_young.
Import lin3h05_origin lin3e526_path.
Definition freeAtT := freeAtO true.
Definition freeLeftT := freeLeftO true.
End lin3h07_young.

Module lin3h09_down.
Import List lin3e17_val lin3e116_abs lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e82_word lin3e190_merge lin3e213_contact lin3e38_lvk
 lin3e213_train lin3e9_inv lin3m2_ahalf lin3e234_fall lin3e247_paid lin3e233_end lin3e233_mark lin3e233_train lin3e233_middle lin3e93_sweep.
(* A single estimate covers the last word with a finite or infinite
   right tail. The charge is independent of the available gap. *)
Lemma return_cost q p I :
 let f:=3+z3 q p in
 scales3 q p -> middle q I ->
 (12*Z.of_nat f<=signal5 q p I (paid4 p) /\
  0<=signal5 q p I 0+Z.of_nat (cOv f)-base f<=8*p4 f)%Z.
Proof.
 intros f A M.
 destruct (train3_range q p I A M) as (_ & B & J).
 destruct (end3_price q p A) as (_ & D).
 set (z:=z3 q p) in *.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 pose proof (paid4_eq p) as U.
 assert (R:(p4 f=64*p4 z)%Z) by (change (p4 (S (S (S z)))=64*p4 z)%Z;rewrite !fourS;lia).
 pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 assert (F:f=3+z) by reflexivity. unfold signal5. fold z. lia.
Qed.
Definition evenRemainG q p I b :=
 Z.to_nat (base (3+z3 q p)-signal5 q p I b-Z.of_nat (cOv (3+z3 q p))).
Theorem down_any q p I b W Z v :
 let f:=3+z3 q p in let t:=evenRemainG q p I b in
 scales3 q p -> middle q I -> paid4 p<=b -> (16*p4 f<=Z.of_nat b)%Z ->
 Rep (after3 q p I (paid4 p)) W Z ->
 forall l Bs r, exists a, (2<=a)%N /\
 (Z.of_nat b-8*p4 f<=Z.of_nat t<=Z.of_nat b)%Z /\
 (Z.of_N a=5+Z.of_nat (full KE [] W v (N.to_nat Z))+signal5 q p I (paid4 p)+lin3e190_merge.bias f)%Z /\
 cfgS (after3 q p I (paid4 p)) W (ls l (btoks Bs)) v ([S0]^^(N.to_nat Z) *> [S0]^^(b-paid4 p) *> r)
 -[tm]->+ overflow3 l Bs f a t r.
Proof.
 intros f t Sc M Paid H R l Bs r.
 destruct (return_cost _ _ _ Sc M) as (D & A). fold f in D,A.
 pose proof (four_pos f).
 assert (E:Z.of_nat t=(Z.of_nat (b-paid4 p)+base f-signal5 q p I (paid4 p)-Z.of_nat (cOv f))%Z).
 { unfold t,evenRemainG. fold f. unfold signal5 in *. lia. }
 destruct (empty_return f (signal5 q p I (paid4 p)) W Z (b-paid4 p)
   ltac:(unfold f;lia) R ltac:(lia) ltac:(lia) l (btoks Bs) v r) as (a & X & Run).
 exists (N.of_nat (5+a)). split;[lia|]. split;[unfold signal5 in *;lia|].
 split;[unfold full;lia|]. rewrite <-E,Nat2Z.id in Run.
 unfold lin3w_wipe.CHr in Run. rewrite lin3d40_hp.rs_rep in Run.
 unfold overflow3. rewrite Nat2N.id. exact Run.
Qed.
End lin3h09_down.

Module lin3e247_value.
Import List lin3e233_mark lin3e233_train lin3e233_end lin3e233_middle lin3r_rules lin3e190_merge lin3e213_contact lin3e247_paid lin3e249_guard
 lin3e82_word lin3e93_sweep.
Definition debt5 q p I b := (signal5 q p I b-base (size5 q p))%Z.
(* The unused zeros belong to the new gap. No marker choice or run
   is needed between the end of one word and the start of the next. *)
Theorem contact5 q p I b W G u l r :
 let f:=size5 q p in let V:=value f (debt5 q p I b) in
 let B:=full KE [] W u (N.to_nat G+(b-paid4 p)) in
 scales3 q p -> lin3e233_middle.middle q I ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 Rep (lin3e233_end.after3 q p I (paid4 p)) W G ->
 within5 f V /\ holding (KE,[],f,V) B l r
   (cfgS (lin3e233_end.after3 q p I (paid4 p)) W l u
     ([S0]^^(N.to_nat G) *> rest5 p b r)).
Proof.
 intros f V B A M (H & T) (X & L & K & E).
 unfold V,f,value,debt5. rewrite Z.sub_add. split;[exact (signal_band _ _ _ _ A M T)|].
 unfold rest5. rewrite <-lin3b1_jump.zeros_add. exists W,(N.of_nat (N.to_nat G+(b-paid4 p))),u.
 split;[|rewrite Nat2N.id;split;reflexivity].
 split;[exact X|]. split;[exact L|]. split;[exact K|].
 change (Eh [] W=(signal5 q p I (paid4 p)+Z.of_N G)%Z) in E.
 unfold signal5 in *. pose proof (paid4_eq p). lia.
Qed.
End lin3e247_value.

Module lin3h10_exit.
Import List lin3e233_end lin3e233_word lin3e107_cfold lin3e213_contact lin3m2_ahalf lin3b1_jump lin3r_rules lin3e197_span lin3b2_rle lin3c3_marker lin3t_round
 lin3e233_middle lin3e233_pass lin3e233_train lin3e233_mark lin3e213_train lin3e38_lvk lin3h09_down lin3e247_paid lin3e93_sweep.
Lemma paid_any q I B p b v Rt c l :
 scales3 q p -> paid4 p<=b ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 lin3e233_middle.middle q I -> holding (firstOdd q I) B l (den Rt 0inf) c ->
 exists dst, c -[tm]->* dst /\
 holding (after3 q p I (paid4 p)) (B+olen1 (lastObj p (paid4 p))) l
    ([S0]^^(b-paid4 p) *> v) dst.
Proof.
 intros A Paid E M Start.
 assert (Right:mk6 *> lin3e197_span.behind (S (S p)) (paid4 p) ([S0]^^(b-paid4 p) *> v)=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zeros_add.
   replace (paid4 p+(b-paid4 p)) with b by lia. reflexivity. }
 rewrite <-Right,tail_any in Start.
 pose proof (lin3f79_base.vobj_ok _ _ _ (end3 q p I (paid4 p) A M
    (Z.eq_le_incl _ _ (eq_sym (paid4_eq p))))) as Step.
 destruct (pass_word _ _ _ _ _ l _ c Step Start) as (dst & Run & End).
 exists dst. exact (conj Run End).
Qed.
Definition amount5 p b B := B+olen1 (lastObj p (paid4 p))+(b-paid4 p).
End lin3h10_exit.

Module lin3h11_token.
Import List lin3e247_paid lin3e626_leaf lin3e213_contact lin3r_rules lin3r_round lin3t_round lin3b2_rle lin3c3_marker lin3e9_inv lin3e41_tow lin3e93_sweep lin3e107_cfold
 lin3e190_merge lin3e221_loop lin3e223_place lin3e227_relay lin3e233_end lin3e233_mark lin3e233_middle lin3e233_pass lin3e233_train lin3e279_rows
 lin3e281_clear lin3e526_stop lin3e582_cap lin3e621_exit lin3e625_shift lin3h05_origin lin3h07_young lin3h08_path lin3h09_down lin3h10_exit.
Definition exitToken q p I B :=
 (Z.of_nat (B+olen1 (lastObj p (paid4 p)))-p4 p-43-32*train3 p I+128*p4 (z3 q p)
  +lin3e190_merge.bias (3+z3 q p))%Z.
Definition tokT ds ss r p := exitToken (lin3e279_rows.child_size ds) p (leafReading ds ss r) (leafMass ds ss r).
Definition gapT ds ss r p b := evenRemainG (lin3e279_rows.child_size ds) p (leafReading ds ss r) b.

(* After paying the last object, both gap cases inherit the same
   register, its mass bound and the return through all preceding rows. *)
Theorem paid_stop n R Q d ds row t c p b tail :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=child_size (d::ds) in let I:=leafReading (d::ds) (row::t) rr in
 let B:=leafMass (d::ds) (row::t) rr in let l:=freeLeftT n Q in
 dP d=upperP ka -> scales3 q p -> paid4 p<=b -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 mk6 *> lin3e197_span.behind (S (S p)) b tail=den R 0inf ->
 freeAtT n R Q (zoneT (d::ds) (row::t) []) c ->
 lin3e233_middle.middle q I /\ (Z.of_nat B<=8*p4 q)%Z /\
 exists Bs mid,
 holding (after3 q p I (paid4 p)) (B+olen1 (lastObj p (paid4 p))) (ls l (btoks Bs))
    ([S0]^^(b-paid4 p) *> tail) mid /\
 forall T a out, (2<=a)%N -> mid -[tm]->+ out ->
 exitForm (ls l (btoks Bs)) (N.to_nat (a-2)) (den T 0inf) out ->
 exists dst, c -[tm]->+ dst /\
 freeAtT n T (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr q I B l E Scale Paid Room H Rear Free.
 pose proof (mass_short ka 1 d ds row t rr ltac:(unfold ka,level;lia) E H) as Bound.
 destruct (path_stopT n R Q d ds row t c E H Free)
   as (src & Path & u & x & Carry & Bs & Ge & (Mid & St) & Gap).
 destruct (paid_any q I B p b tail R src (ls l (btoks Bs)) Scale Paid Rear Mid St)
   as (mid & Run & Hit).
 split;[exact Mid|]. split;[exact Bound|]. exists Bs,mid. split;[exact Hit|].
 intros T a out Two End Exit.
 specialize (Gap (N.to_nat (a-2)) T (upperP ka)).
 replace (N.of_nat (N.to_nat (a-2)+2)) with a in Gap by (clear - Two;lia).
 destruct (shift_exit true n Q u x Bs _ T _ out Room Carry Ge Exit Gap) as (dst & Move & Next).
 exists dst. split;[|exact Next].
 exact (progress_trans _ _ _ _ Path
    (evstep_progress_trans _ _ _ _ Run (progress_trans _ _ _ _ End Move))).
Qed.
End lin3h11_token.

Module lin3h09_side.
Import lin3e197_span lin3b2_rle lin3c3_marker lin3e25_body lin3h07_young.
Definition farSide (death:bool) (s g:nat) (tail:side) R : Prop :=
 if death then mk6 *> lin3e197_span.behind s g tail=den R 0inf
 else lin3m2_ahalf.WOv s *> [S0]^^g *> tail=den R 0inf.
Definition irrFar n (death:bool) s g tail Q z c :=
 Fin tail /\ exists R, farSide death s g tail R /\ freeAtT n R Q z c.
End lin3h09_side.

Module lin3e242_exit.
Import List lin3r_rules lin3e98_frz0 lin3e213_contact lin3e240_guard lin3m2_ahalf lin3e240_finish lin3e240_pass lin3e242_limit lin3e242_fall
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem through_plain q p D B g l tail c :
 let e:=finalSize q p in
 scales4 q p -> plain_ready q p (value q D) -> (32*p4 e<=Z.of_nat g)%Z ->
 holding (KE,[],q,value q D) B l (WOv (S p) *> [S0]^^g *> tail) c ->
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 c -[tm]->+ exit4 e l y b tail.
Proof.
 intros e H M G R.
 pose proof (proj1 (far4 _ _ _ g H M G)) as E.
 destruct (pass4 q p D B l ([S0]^^(g-Nfz p) *> tail) c H M) as (d & A & Y).
 { rewrite <-lin3b1_jump.zeros_add. replace (Nfz p+(g-Nfz p)) with g by lia. exact R. }
 destruct (finish4 q p D B g l tail d H M G Y) as (y & b & L & U & Walk).
 exists y,b. exact (conj L (conj U (evstep_progress_trans _ _ _ _ A Walk))).
Qed.
End lin3e242_exit.

Module lin3e246_mass.
Import List lin3b1_jump lin3e38_lvk lin3e213_train lin3e136_gap lin3e38_sz lin3e98_frz0 lin3e107_cfold lin3e93_sweep.
Local Open Scope Z_scope.
Lemma frozen_cells p : (10<=p)%nat -> Z.of_nat (length (fzBL p (Nfz p)))<=16*p4 p.
Proof.
 intro P. pose proof (frz_room0 p) as H.
 unfold fzBL. rewrite !length_app,flat_len,!lpow_length.
 cbn [rl rtl length] in H |- *.
 pose proof (p4_Lp p) as L. rewrite fourS in L.
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as R. rewrite <-p4_eq in R. lia.
Qed.
End lin3e246_mass.

Module lin3e246_credit.
Import List lin3e240_guard lin3e242_limit lin3e242_fall lin3e213_train lin3e213_contact lin3e216_room lin3e246_mass lin3e93_sweep.
Local Open Scope Z_scope.
Lemma credit_upper q p D B : scales4 q p -> within4 q (value q D) ->
 Z.of_nat B<=p4 q -> credit4 q p D B<=10*p4 (finalSize q p).
Proof.
 intros S0a W C.
 pose proof (proj2 (ending_bounds _ _ _ S0a W)) as T.
 pose proof (frozen_cells p (proj1 S0a)) as U.
 pose proof (proj1 (proj2 (wake_space q p S0a))) as V.
 pose proof (compare_p4 (S q) (finalSize q p) ltac:(unfold finalSize;lia)) as G.
 rewrite fourS in G. unfold credit4. rewrite fourS. lia.
Qed.
End lin3e246_credit.

Module lin3h10_token.
Import List lin3e306_descend lin3e20_zone lin3e42_fast lin3e306_gap lin3e306_contact lin3e240_guard lin3e216_room lin3e213_train lin3e246_credit
 lin3e242_fall lin3e242_limit lin3e539_limit lin3e93_sweep lin3e560_gap.
Local Open Scope Z_scope.
Lemma credit_mass q p D B : credit4 q p D B=credit4 q p D 0+Z.of_nat B.
Proof. unfold credit4. cbv zeta. rewrite !Nat2Z.inj_add. cbn [Nat.add]. lia. Qed.
(* The deficit band fixes the price even before the contact is run. *)
Theorem frozen_price C p x h :
 let q:=PEof C in let D:=lin3e306_gap.deficit C x h in
 RegA C -> 0<=x -> 4*x<=4^Z.of_nat C -> scales4 q p -> p4 q<=2*D<3*p4 q ->
 strongPrice (S (p+q)) (Z.to_nat (credit4 q p D (contact_mass C x h))).
Proof.
 intros q D R A B Sc [L U].
 pose proof (point_bound C x h R A B L) as M. fold q in M.
 pose proof (wake_band q D ltac:(destruct Sc;lia) L U) as W.
 pose proof (credit_upper q p D 0 Sc W ltac:(pose proof (four_pos q);lia)) as T.
 pose proof (proj1 (ending_bounds _ _ _ Sc W)) as Low.
 pose proof (compare_p4 (S (S (S (S q)))) (finalSize q p) ltac:(unfold finalSize,scales4 in *;lia)) as G.
 pose proof (four_pos (p+q)).
 rewrite credit_mass. unfold strongPrice,credit4,finalSize in *.
 change (2+(p+q))%nat with (S (S (p+q))) in *.
 rewrite !fourS in G. rewrite !fourS in T. rewrite !fourS. lia.
Qed.
End lin3h10_token.

Module lin3h09_frozen.
Import List lin3e610_shift lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e299_loose
 lin3e306_contact lin3e306_descend lin3e306_gap lin3e41_tow lin3e537_drive lin3e539_unwind lin3e9_inv lin3e240_guard lin3e227_relay lin3e25_body lin3e242_exit
 lin3e242_fall lin3e242_limit lin3h05_origin lin3h07_young lin3h08_path lin3e240_size lin3e136_gap lin3e213_train lin3e213_contact lin3e93_sweep lin3e42_fast
 lin3e560_gap lin3h09_side lin3h10_token.
Lemma frozen_reserve q p I g :
 let e:=finalSize q p in let V:=(ending4 q p I-Z.of_nat (g-lin3e98_frz0.Nfz p))%Z in
 scales4 q p -> within4 q I -> (32*p4 e<=Z.of_nat g)%Z ->
 (Z.of_nat g-16*p4 e<=gdead e V /\ gdead e V<=Z.of_nat g)%Z.
Proof.
 intros e V H M G.
 pose proof (ending_bounds _ _ _ H M) as (U0 & U). fold e in U0,U.
 pose proof (lin3e240_size.rear_cost p (proj1 H)) as K.
 pose proof (compare_p4 (S (S p)) e ltac:(unfold e,finalSize;lia)) as B. rewrite !fourS in B.
 pose proof (lin3e38_lvk.p4_lin e ltac:(unfold e,finalSize;destruct H;lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp (e-1)) as P. replace (S (e-1)) with e in P by (unfold e,finalSize;lia).
 pose proof (four_pos e). pose proof (four_pos p).
 unfold gdead,V. rewrite fourS. lia.
Qed.
Local Opaque p4.
Lemma store_death e b tail : Fin tail -> exists T, mk6 *> lin3e197_span.behind e b tail=den T 0inf.
Proof.
 intro R. assert (H:Fin (mk6 *> lin3e197_span.behind e b tail)).
 { unfold lin3e197_span.behind.
   apply Fin_app. apply Fin_pow. apply Fin_trainR. apply Fin_app.
   apply Fin_pow. apply Fin_app. apply Fin_pow. exact R. }
 destruct H as (T & E). exists T. exact E.
Qed.
Theorem frozen_stepT n Q ds ss C x v c p g tail :
 let ka:=level n in let r:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=PEof C in let e:=finalSize q p in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 let y:=Z.to_nat (credit4 q p D B) in let b:=Z.to_nat (rest4 q p D g) in
 roomAtO true n Q -> scales4 q p -> (32*p4 e<=Z.of_nat g)%Z ->
 drives (upperP ka) ds ss r C x v ->
 irrFar n false (S p) g tail Q (zoneT ds ss [loose C v]) c ->
 (RegA C -> (0<=x)%Z -> (4*x<=4^Z.of_nat C)%Z -> strongPrice (S (p+q)) y) /\
 exists dst, c -[tm]->* dst /\ irrFar n true e b tail (S Q) (refill ds ss r y) dst /\
 b<=g /\ (Z.of_nat g-16*p4 e<=Z.of_nat b)%Z.
Proof.
 intros ka r q e D B y0 b0 Room Scale Far D0 (F & R & Eq & Free).
 unfold y0,b0,farSide in *.
 destruct (open_upT _ _ _ _ _ Free) as (s & m & Y0 & Data & A1 & B1 & ->).
 destruct (D0 s m Y0 A1 B1 (freeLeftT n Q) R) as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as (Bs & Ge & (Band & Ready) & Gap).
 rewrite <-Eq in Ready.
 pose proof (lin3e240_guard.wake_band q D ltac:(destruct Scale;lia) (proj1 Band) (proj2 Band)) as M.
 destruct (through_plain q p D B g (ls (freeLeftT n Q) (btoks Bs)) tail mid
   Scale (lin3e240_finish.ready4 _ _ _ Scale M) Far Ready) as (y & b & Yv & Bv & Run).
 destruct (store_death e b tail F) as (T & Store).
 specialize (Gap y T (upperP ka)). rewrite <-Store in Gap.
 destruct (shift_tokenO true n Q s m Bs y (lin3e197_span.behind e b tail) T _ Room Data Ge
    (token_height (S (p+q)) y (proj2 Yv)) Gap)
   as (dst & Path & Out).
 assert (Res:b<=g /\ (Z.of_nat g-16*p4 e<=Z.of_nat b)%Z).
 { assert (L:(Z.of_nat g-16*p4 e<=rest4 q p D g /\ rest4 q p D g<=Z.of_nat g)%Z)
     by exact (frozen_reserve q p (value q D) g Scale M Far).
   rewrite <-(proj1 Bv) in L. clear - L. lia. }
 fold q D B in Yv,Bv.
 split.
 - intros Reg X0 X1. exact (frozen_price C p x _ Reg X0 X1 Scale Band).
 - rewrite <-(proj1 Yv),<-(proj1 Bv),!Nat2Z.id.
   exists dst. split.
   + apply progress_evstep. exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run Path)).
   + exact (conj (conj F (ex_intro _ T (conj Store Out))) Res).
Qed.
End lin3h09_frozen.

Module lin3e624_vpaid.
Import List lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c3_marker lin3e51_wakef lin3e213_train lin3e214_end lin3e233_middle lin3e292_room
 lin3e292_choose lin3e402_gate lin3e402_end lin3e402_finish lin3e409_rows lin3e624_price lin3e621_exit lin3e197_span lin3e25_body lin3e59_chain
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition vTail (o:bool) y :=
 if o then mk6 *> lin3e197_span.behind (S y) 0 0inf
 else fzB (S y) 0inf.
Definition vAmount (o:bool) y t B :=
 (Z.of_nat (B+10)+(if o then oneEnd y t+p4 (S (S y))-4*Z.of_nat (S y)-6
 else evenEnd y t-4*Z.of_nat (S (S y))-5-Z.of_nat (tlen tE)))%Z.
Lemma v_large o q p I B :
 let y:=heightAt o q p in let t:=vBill o q p I in
 separation q p -> lin3e233_middle.middle q I ->
 (p4 y<=vAmount o y t B)%Z.
Proof.
 intros y t A M. destruct (v_bill o q p I A M) as (_ & T). fold t y in T.
 pose proof (four_pos (widthAt o p)).
 assert (Y:10<=y) by (unfold y,heightAt,widthAt;destruct A;destruct o;lia).
 pose proof (scale_square y Y).
 unfold vAmount,oneEnd,evenEnd. rewrite !fourS.
 change (tlen tE) with 0. unfold vLimit in T. destruct o;nia.
Qed.
Lemma v_form o y t B l dst :
 (1<=vAmount o y t B)%Z -> outcome o y t l B dst ->
 let v:=Z.to_nat (vAmount o y t B) in
 exitForm l v (vTail o y) dst.
Proof.
 intros L (X & U) v. unfold v,vAmount. destruct o; destruct U as [-> E].
 - left. eexists. split;[reflexivity|]. unfold died,lin3w_wipe.CHr,lin3e197_span.behind.
   unfold vAmount in L. cbv iota in L.
   match goal with |- context[Z.to_nat ?a + 2] => replace (Z.to_nat a+2) with X by lia end.
   replace (S y-1) with y by lia. reflexivity.
 - right. unfold frozen. unfold vAmount in L. cbv iota in L.
   match goal with |- context[S (Z.to_nat ?a)] => replace (S (Z.to_nat a)) with X by lia end.
   reflexivity.
Qed.
Lemma v_finite o y : Fin (vTail o y).
Proof.
 destruct o;[apply finite_after|apply lin3e59_chain.Fin_fzB;exists (@nil run);reflexivity].
Qed.
End lin3e624_vpaid.

Module lin3e626_kind.
Import List lin3c3_marker lin3m2_ahalf lin3e292_choose lin3e292_end lin3e197_span lin3e293_walk lin3e624_vpaid lin3e605_split lin3e612_all
 lin3e366_train lin3e77_real lin3e476_step lin3e51_wakef lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Inductive suffixKind := Swept (one:bool) | DeathTrain | PlainB | FrozenV.
Definition suffix (s:suffixKind) p :=
 match s with
 | Swept one => right_at one p
 | DeathTrain => mk6 *> lin3e197_span.behind (S (S p)) 0 0inf
 | PlainB => fzB (S p) 0inf
 | FrozenV => lin3e52_even.fzV (S (S p)) 0inf
 end.
Definition nextKind s rho :=
 match s with
 | Swept one => if (if ic then one else false) then (if Nat.eqb rho 1 then FrozenV else DeathTrain) else
                 if Nat.eqb rho (if one then 0 else 1) then DeathTrain
                 else if one then FrozenV else PlainB
 | DeathTrain => PlainB
 | PlainB => if Nat.even rho then DeathTrain else FrozenV
 | FrozenV => if Nat.even rho then PlainB else DeathTrain
 end.
Definition nextSize s p q rho :=
 let o:=negb (Nat.even rho) in
 match s with
 | Swept one =>
    let w:=farSize one p in
    if (if ic then one else false) then (if Nat.eqb rho 1 then S (w+S q) else w+S q) else
    if Nat.eqb rho (if one then 0 else 1) then w+q
    else if one then S ((if Nat.eqb rho 1 then p-2 else p-1)+q)
    else S (w+q)
 | DeathTrain => sizeD q p-2
 | PlainB => sizeAt o q p-2
 | FrozenV => if o then heightAt o q p-1 else heightAt o q p
 end.
Definition payBand p q v :=
 (p4 (p+q)<=Z.of_nat v<=8192*p4 (p+q))%Z.
Lemma swept_transition one p q rho :
 snd (exitRear one p q rho)=
 suffix (nextKind (Swept one) rho) (nextSize (Swept one) p q rho).
Proof.
 unfold exitRear,nextKind,nextSize. destruct (if ic then one else false) eqn:E.
 - destruct ic,one;try discriminate E. unfold lin3h102_rows.iceRear,farSize. cbv zeta. destruct (Nat.eqb rho 1);reflexivity.
 - rewrite Nat.add_succ_r. destruct (Nat.eqb rho (if one then 0 else 1));[reflexivity|]. destruct one;reflexivity.
Qed.
Lemma train_transition p q rho :
 WOv (sizeD q p) *> 0inf=suffix (nextKind DeathTrain rho) (nextSize DeathTrain p q rho).
Proof.
 cbn [suffix nextKind nextSize]. set (u:=sizeD q p).
 assert (H:2<=u) by (unfold u,sizeD;lia).
 replace u with (S (S (u-2))) at 1 by lia. apply WOv_fzB. lia.
Qed.
Lemma B_transition p q rho :
 let o:=negb (Nat.even rho) in
 afterWord o (sizeAt o q p)=suffix (nextKind PlainB rho) (nextSize PlainB p q rho).
Proof.
 unfold nextKind,nextSize. destruct (Nat.even rho);cbn [negb suffix afterWord];
  match goal with |- context[sizeAt ?o q p]=> replace (S (S (sizeAt o q p-2))) with (sizeAt o q p) by (unfold sizeAt,extent;lia) end;reflexivity.
Qed.
Lemma V_transition p q rho :
 let o:=negb (Nat.even rho) in
 vTail o (heightAt o q p)=suffix (nextKind FrozenV rho) (nextSize FrozenV p q rho).
Proof.
 unfold nextKind,nextSize. destruct (Nat.even rho);[reflexivity|].
 cbn [negb suffix vTail].
 replace (S (S (heightAt true q p-1))) with (S (heightAt true q p)) by (unfold heightAt;lia).
 reflexivity.
Qed.
End Far.
End lin3e626_kind.

Module lin3e625_walk.
Import List lin3r_rules lin3r_round lin3b2_rle lin3e25_body lin3m2_ahalf lin3e292_return lin3e293_walk lin3e409_rows lin3e621_exit lin3e626_kind.
Definition paidEnd src l p q r :=
 Fin r /\ exists v dst, payBand p q v /\ src -[tm]->+ dst /\ exitForm l v r dst.

Lemma plain_exit l a r : 2<=a ->
 exitForm l (a-2) r (l {{C}}> [S1] *> [S0]^^a *> r).
Proof.
 intro A. right. unfold lin3w_wipe.CHr.
 pose proof (lin3r_round.rs_repP (S (a-2)) [] r) as E. rewrite app_nil_r in E.
 rewrite E. set (v:=a-2). replace a with (S (S v)) by lia. reflexivity.
Qed.

Lemma pay_bare c l p q e a :
 (2<=a)%N -> payBand p q (N.to_nat (a-2)) ->
 c -[tm]->+ l {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv e *> 0inf ->
 paidEnd c l p q (WOv e *> 0inf).
Proof.
 intros Min Paid Run. split;[apply Fin_app;exists (@nil run);reflexivity|].
 exists (N.to_nat a-2). eexists. split;[rewrite N2Nat.inj_sub in Paid;exact Paid|].
 split;[exact Run|apply plain_exit;lia].
Qed.

Lemma pay_back c l p q o e a :
 2<=a -> payBand p q (a-2) -> c -[tm]->+ backState o e l a ->
 paidEnd c l p q (afterWord o e).
Proof.
 intros Min Paid Run. split.
 - destruct o;[apply lin3e53_q3.Fin_fzV|apply finite_after].
 - exists (a-2). eexists. split;[exact Paid|]. split;[exact Run|].
   destruct o;[apply plain_exit;exact Min|].
   left. eexists. split;[reflexivity|]. replace (a-2+2) with a by lia. reflexivity.
Qed.
End lin3e625_walk.

Module lin3e626_limit.
Import List lin3k_phi lin3e213_train lin3e214_end lin3e216_room lin3e233_middle lin3e292_room lin3e292_end lin3e292_choose lin3e402_gate
 lin3e292_sweep lin3e292_return lin3e624_price lin3e624_run lin3e624_vpaid lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma size_cost o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 let h:=p4 (heightAt o q p) in
 Z.of_nat (B+8*Lp (widthAt o p)+4*p+22)<=12*h /\
 p4 (p+q)<=h<=16*p4 (p+q).
Proof.
 intros A M L h. destruct (ranges _ _ _ A M) as (_ & T & W & X & Y & _).
 pose proof (scale_square p ltac:(destruct A;lia)) as Z0.
 pose proof (compare_p4 q (heightAt o q p) ltac:(unfold heightAt,widthAt;destruct o;lia)).
 pose proof (compare_p4 (p+q) (heightAt o q p) ltac:(unfold heightAt,widthAt;destruct o;lia)).
 pose proof (compare_p4 (heightAt o q p) (S (S (p+q))) ltac:(unfold heightAt,widthAt;destruct o;lia)) as E.
 rewrite !fourS in E. unfold h. destruct o;cbn [widthAt] in *;nia.
Qed.
Lemma B_cap o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 backValue o q p I B<=8192*p4 (p+q).
Proof.
 intros A M L. destruct (size_cost o q p I B A M L) as (H & _ & U).
 destruct (v_bill o q p I A M) as (_ & T).
 pose proof (four_pos (widthAt o p)).
 pose proof (four_pos (heightAt o q p)).
 unfold backValue,score,totalLen,exitValue,sizeAt. unfold vBill,vLimit in T.
 unfold extent. destruct o;cbv iota.
 - lia.
 - change (2+heightAt false q p)%nat with (S (S (heightAt false q p))). rewrite !fourS. lia.
Qed.
Lemma V_cap o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 vAmount o (heightAt o q p) (vBill o q p I) (B+vSize o p-10)<=8192*p4 (p+q).
Proof.
 intros A M L. destruct (size_cost o q p I B A M L) as (H & _ & U).
 destruct (v_bill o q p I A M) as (T & _).
 pose proof (four_pos (widthAt o p)).
 pose proof (four_pos (heightAt o q p)).
 unfold vAmount,vSize,oneEnd,evenEnd. rewrite !fourS. destruct o;lia.
Qed.
End lin3e626_limit.

Module lin3e250_token.
Import List lin3t_round lin3b1_jump lin3e34_tr lin3e216_room lin3e213_train lin3e249_fall lin3e249_room lin3e213_contact lin3e249_guard lin3e249_pass
 lin3e240_guard lin3e249_range lin3e249_end lin3r20_round lin3e38_lvk lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem token5_band q p D B a :
 scales5 q p -> within5 q (value q D) ->
 (Z.of_nat B<=256*p4 q)%Z -> Z.of_N a=token5 q p D B ->
 (p4 (p+q)<=Z.of_N (a-2) /\ Z.of_N a<=64*p4 (p+q))%Z.
Proof.
 intros H M U E.
 destruct (train5_bounds _ _ _ H M) as (_ & Low & High).
 destruct (wake_space _ _ (proj1 H)) as (_ & Scale & Len).
 set (z:=p+q) in *.
 assert (K:10<=z) by (destruct H as ((P & _) & _);unfold z;lia).
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (compare_p4 (S (S (S (S q)))) z ltac:(unfold z;destruct H as ((J & _) & _);lia)) as ScaleB.
 rewrite !fourS in ScaleB.
 unfold token5,endV5,lin3e190_merge.bias in E. fold z in E.
 unfold final5,word5 in E. lia.
Qed.
End lin3e250_token.

Module lin3e631_death.
Import lin3r_rules lin3d25_train lin3e213_train lin3e51_wake lin3r_round lin3w_wipe lin3e626_kind lin3e17_val lin3d28_dd
 lin3e107_cfold lin3e136_fs lin3e197_span lin3e13_turn lin3e52_even lin3e82_word lin3e292_return lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma death_markers p :
 suffix DeathTrain p=trainR (dts (S (S p))) (Dd *> 0inf).
Proof.
 unfold suffix,lin3e197_span.behind.
 replace (S (S p)-1) with (S p) by lia.
 rewrite dts_train by lia. rewrite dts_dtsN. reflexivity.
Qed.
Definition deathPay q m D B :=
 (1+Z.of_nat (B+trainMass m+15)+64*trainOut q m D+80-4*Z.of_nat (3+(m+q)))%Z.
Lemma death_finish q m D B l c :
 10<=m -> tailState q m D B l (Dd *> 0inf) c ->
 exists a,2<=a /\ Z.of_nat a=deathPay q m D B /\
 c -[tm]->+ backState true (3+(m+q)) l a.
Proof.
 intros A (R & U & X & G & n & RX & M & ->).
 set (z:=m+q) in *. set (T:=trainOut q m D) in *.
 cbn [clS] in M.
 pose proof (four_pos 0).
 assert (F:vend (KE,[],z,T) true 0=Some (KV,[],3+z,(64*T+80)%Z)).
 { unfold vend,lval. rewrite R. change (hv []) with 0%Z. rewrite Z.mul_0_l,Z.add_0_r.
   rewrite (proj2 (Z.leb_le 0 (T+Z.of_nat 2)) ltac:(lia)). change (Z.of_N 0) with 0%Z. rewrite Z.sub_0_r. reflexivity. }
 destruct (freeze_blank _ _ _ (3+z) _ ltac:(lia) KV (vendC_ok _ _ _ _ F) ltac:(lia)
    X G RX l [] n) as (a & Run & Eq).
 change (Z.of_nat a=(Z.of_nat (n+cl KE [] X+N.to_nat G+(15+0))+ (64*T+80)-4*Z.of_nat (3+z))%Z) in Eq.
 exists (S a). split;[lia|]. split;[unfold deathPay;fold T z;lia|].
 unfold lin3w_wipe.CHr in Run. change (rs (repeat Tp a) _) with
   (rs (tl0 (repeat Tp (S a))) (lin3e52_even.fzV (3+z) 0inf)) in Run.
 rewrite rs_tl0_rep in Run. exact Run.
Qed.
End Far.
End lin3e631_death.

Module lin3h23_wordb.
Import List lin3r_rules lin3e213_train lin3e213_contact lin3e240_finish lin3m2_ahalf lin3e242_exit lin3e197_span lin3e242_limit lin3e93_sweep lin3e249_guard
 lin3e242_fall lin3e44_reach.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma ready5 q p I : scales5 q p -> within5 q I -> plain_ready q p I.
Proof. intros H M. destruct (wake5_guards _ _ _ H M) as (A & B & _). exact (conj A B). Qed.
Lemma ending_bounds5 q p I : scales5 q p -> within5 q I ->
 let e:=finalSize q p in
 12*Z.of_nat e<=ending4 q p I /\ ending4 q p I<=5*p4 e.
Proof. intros H M. exact (ending_ready _ _ _ (proj1 H) (ready5 _ _ _ H M)). Qed.
Local Open Scope nat_scope.
Theorem overflowB q p D B l c :
 let e:=finalSize q p in
 scales5 q p -> within5 q (value q D) ->
 holding (KE,[],q,value q D) B l (WOv (S p) *> 0inf) c ->
 exists y, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 forall b, c -[tm]->+ exit4 e l y b 0inf.
Proof.
 intros e H M R.
 destruct (through_plain q p D B (Z.to_nat (32*p4 e)) l 0inf c (proj1 H) (ready5 _ _ _ H M)) as (y & b0 & Ly & _ & Run).
 { clear. unfold e. pose proof (four_pos (finalSize q p)). lia. }
 { rewrite lin3e44_reach.zeros_blank. exact R. }
 exists y. split;[exact Ly|]. intro b.
 unfold exit4,lin3e197_span.behind in *. rewrite lin3e44_reach.zeros_blank in Run.
 rewrite lin3e44_reach.zeros_blank. exact Run.
Qed.
End lin3h23_wordb.

Module lin3e631_price.
Import List lin3e213_contact lin3e213_train lin3e214_end lin3e216_room lin3e38_lvk lin3e240_guard lin3e240_train lin3e242_limit lin3e242_fall
 lin3e249_guard lin3e631_death lin3e246_mass lin3h23_wordb lin3e93_sweep.
Lemma hitB_upper f v D B :
 scales5 f v -> within5 f (value f D) -> (Z.of_nat B<=256*p4 f)%Z ->
 (credit4 f v D B<=11*p4 (finalSize f v))%Z.
Proof.
 intros K Band Amount.
 pose proof (proj2 (ending_bounds5 _ _ _ K Band)) as End.
 pose proof (frozen_cells v ltac:(destruct K as ((V & _) & _);lia)) as Fz.
 set (e:=finalSize f v) in *.
 pose proof (compare_p4 (4+f) e ltac:(unfold e,finalSize;destruct K as ((V & _) & _);lia)) as ScaleB.
 rewrite p4plus in ScaleB. change (p4 4) with 256%Z in ScaleB.
 pose proof (compare_p4 (S (S v)) e ltac:(unfold e,finalSize;lia)) as C.
 rewrite !fourS in C. unfold credit4. fold e. rewrite fourS. lia.
Qed.
Lemma hitT_upper f v D B a :
 scales5 f v -> within5 f (value f D) -> (Z.of_nat B<=256*p4 f)%Z ->
 Z.of_nat a=deathPay f (S v) D B -> (p4 (v+f+3)<=Z.of_nat a<=11*p4 (v+f+3))%Z.
Proof.
 intros ((P & L & U) & Big) (Low & High) Amount Eq.
 pose proof (p4_lin f ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (p4_lin v ltac:(lia)) as V. rewrite <-p4_eq in V.
 assert (Wide:v+4<=f).
 { destruct (le_dec (v+4) f);[assumption|].
   pose proof (compare_p4 f (S (S (S v))) ltac:(lia)) as C. rewrite !fourS in C. lia. }
 destruct (train_limits f (S v) (value f D) ltac:(unfold scales4;lia))
   as (_ & _ & Lo & Hi).
 pose proof (mass_formula (S v)) as M.
 rewrite fourS in Lo,Hi,M. unfold deathPay,trainOut in Eq.
 replace (v+f+3) with (S (S (S (v+f)))) by lia. rewrite !fourS,p4plus.
 assert (C:(5*p4 f<=16*(value f D-4*p4 v))%Z) by lia.
 assert (D0:(value f D<=2*p4 f)%Z) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 v) ltac:(lia) C) as Bottom.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 v) ltac:(lia) D0) as Top.
 pose proof (compare_p4 4 v ltac:(lia)) as Base. change (p4 4) with 256%Z in Base.
 pose proof (Z.mul_le_mono_nonneg_r 256 (p4 v) (p4 f) ltac:(lia) ltac:(lia)).
 ring_simplify in Lo. ring_simplify in Hi.
 ring_simplify in Bottom. ring_simplify in Top. lia.
Qed.
End lin3e631_price.

Module lin3e628_ratio.
Import lin3e626_kind.
Section Far. Context {ic:lin3e476_step.Far}.
Definition slack s :=
 match s with FrozenV=>6 | PlainB=>4 | _=>2 end.
Definition stableSize s p q :=
 (match s with Swept _=>False | _=>True end) /\
 20<=p /\ p+6<=q /\ q+slack s<=3*p.
End Far.
End lin3e628_ratio.

Module lin3e631_shape.
Import lin3e628_ratio lin3e626_kind lin3e93_sweep.
Section Far.
(* At a short exit the kind fixes the incoming suffix and its
   successor. For a return of total height e, the two widths and
   the price all follow from this one index. *)
Definition shortSuffix k :=
 match k with KE=>PlainB | K1=>DeathTrain | KV=>FrozenV end.
Definition returnKind k :=
 match k with KE=>DeathTrain | K1=>FrozenV | KV=>PlainB end.
Definition returnWidth k e := match k with K1=>e | _=>e-2 end.
Definition returnHeight k e := match k with KE=>e | K1=>e+1 | KV=>e-2 end.
Definition returnBand k e a :=
 let h:=returnHeight k e in (p4 h<=Z.of_N a<=64*p4 h)%Z.
End Far.
End lin3e631_shape.

Module lin3e631_frozen.
(* On every suffix, the common price range suffices to buy the next row. *)
Import List lin3r_rules lin3b2_rle lin3e93_sweep lin3e213_contact lin3e213_train lin3e242_limit lin3e249_guard lin3e249_fall lin3e249_room lin3e250_token
 lin3e38_lvk lin3m2_ahalf lin3e77_real lin3e25_body lin3e610_shift lin3e621_exit lin3e625_walk lin3e626_kind lin3e631_shape lin3e631_death lin3e631_price
 lin3h23_wordb.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma finish_even k q v D B l c :
 let e:=2+v+q in let r:=suffix (returnKind k) (returnWidth k e) in
 scales5 q v -> within5 q (value q D) -> (Z.of_nat B<=256*p4 q)%Z ->
 holding (KE,[],q,value q D) B l (suffix (shortSuffix k) (v-1)) c ->
 Fin r /\ exists a dst, (2<=a)%N /\ returnBand k e a /\
 c -[tm]->+ dst /\ exitForm l (N.to_nat (a-2)) r dst.
Proof.
 intros e r K Band Bound Start.
 pose proof K as ((V & L & U) & Big).
 unfold r,e,returnBand. destruct k;cbn [shortSuffix returnKind returnWidth returnHeight] in *.
 - replace (2+v+q-2) with (v+q) by lia.
   replace (2+v+q) with (finalSize q v) by (unfold finalSize;lia).
   cbn [suffix] in Start. replace (S (v-1)) with v in Start by lia.
   rewrite <-(WOv_fzB v 0inf ltac:(lia)) in Start.
   destruct (overflowB q v D B l c K Band Start) as (y & (Eq & Low) & End).
   pose proof (hitB_upper _ _ _ _ K Band Bound) as High.
   pose proof (token_height (S (v+q)) y Low) as Two.
   cbn [suffix]. replace (S (S (v+q))) with (finalSize q v) by (unfold finalSize;lia).
   split;[apply lin3e409_rows.finite_after|]. exists (N.of_nat y). eexists. split;[lia|].
   split;[rewrite nat_N_Z;lia|]. split;[exact (End 0)|].
   left. eexists. split;[reflexivity|].
   replace (N.to_nat (N.of_nat y-2)+2) with y by lia. reflexivity.
 - replace (2+v+q+1) with (v+q+3) by lia.
   rewrite death_markers in Start. replace (S (v-1)) with v in Start by lia.
   pose proof (p4_lin q ltac:(lia)) as F. rewrite <-p4_eq in F.
   pose proof (p4_lin v ltac:(lia)) as P. rewrite <-p4_eq in P.
   pose proof (gapZ v) as G. rewrite fourS in G.
   assert (Reserve:(p4 (S v)+16*Z.of_nat q+24<=value q D)%Z)
     by (rewrite fourS;destruct Band;lia).
   destruct (through_KE _ _ _ _ _ _ _ _ Reserve ltac:(replace (S v-1) with v by lia;lia) Start)
     as (last & Step & Tail).
   destruct (death_finish q (S v) D _ _ _ ltac:(lia) Tail) as (a & Two & Price & End).
   pose proof (hitT_upper _ _ _ _ _ K Band Bound Price) as Paid.
   cbn [suffix]. replace (S (S (2+v+q))) with (3+(S v+q)) by lia.
   split;[apply lin3e53_q3.Fin_fzV|]. exists (N.of_nat a). eexists. split;[lia|].
   split;[rewrite nat_N_Z;lia|].
   split;[exact (evstep_progress_trans _ _ _ _ Step End)|].
   replace (N.to_nat (N.of_nat a-2)) with (a-2) by lia. apply plain_exit. exact Two.
 - replace (2+v+q-2) with (v+q) by lia.
   cbn [suffix] in Start. replace (S (v-1)) with v in Start by lia.
   destruct (overflowV q v D B l c K Band Start) as (a & Two & Eq & End).
   assert (R:suffix PlainB (v+q)=WOv (final5 (v+q)) *> 0inf).
   { change (final5 (v+q)) with (S (S (v+q))). rewrite WOv_fzB by lia.
     reflexivity. }
   rewrite R. split;[apply Fin_app;exists (@nil run);reflexivity|].
   exists a. eexists. split;[exact Two|].
   split;[pose proof (token5_band _ _ _ _ _ K Band Bound Eq);lia|].
   split;[exact End|]. rewrite N2Nat.inj_sub. apply plain_exit. lia.
Qed.
End Far.
End lin3e631_frozen.

Module lin3e630_band.
Import lin3e20_zone lin3e560_gap lin3e626_kind lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope.
Lemma direct_band C p v :
 (20<=p)%nat -> (p+6<=S C)%nat -> payBand p (S C) v -> seedBand C (N.of_nat v).
Proof.
 intros L U [Y B].
 pose proof (compare_p4 (3+S C) (p+S C) ltac:(lia)) as W.
 pose proof (compare_p4 (8+(p+S C)) (PEof C) ltac:(unfold PEof;lia)) as M.
 rewrite p4plus in W,M. change (p4 3) with 64 in W. change (p4 8) with 65536 in M.
 unfold seedBand. lia.
Qed.
End lin3e630_band.

Module lin3i10_pay.
Import lin3r_rules lin3e197_span lin3e233_train lin3e366_train lin3k_phi lin3w_wipe lin3e38_lvk lin3e25_body lin3e621_exit lin3e620_ceil lin3e620_drop
 lin3e610_bound lin3e402_band lin3e401_first lin3e213_train lin3e409_rows lin3e116_abs lin3e401_scale lin3e402_end lin3e233_mark lin3e216_room lin3e214_end
 lin3e93_sweep.
Lemma one_low z p J :
 (10<=p)%nat -> (p+6<=z)%nat -> bres J=1%nat -> (4*J<=3*p4 (S z)+608)%Z ->
 (14*p4 (p+z)<=15*trv p (pairV z p J))%Z.
Proof.
 intros P L M C.
 pose proof (trv_formula p (pairV z p J)) as T.
 unfold pairV,firstV,priceV in *. cbv zeta in *. rewrite M in *. cbn [Nat.eqb] in *.
 pose proof (four_pos p) as P0. pose proof (four_pos z) as Z0.
 pose proof (compare_p4 (p+6) z L) as Cz. rewrite p4plus in Cz. change (p4 6) with 4096%Z in Cz.
 rewrite !fourS in *. rewrite p4plus.
 set (a:=p4 p) in *. set (c:=p4 z) in *.
 set (h:=((-J+3+4*c)/2)%Z) in *.
 assert (H:(c-151<=2*h)%Z) by (unfold h;lia).
 assert (K:(c<=4*(h-(2*(4*(4*a))-2))+4-(2*(4*a)-2)+2)%Z) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) K) as Q.
 assert (X:(a*a*4096<=a*c)%Z) by (pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) Cz);lia).
 clear - C T P0 Cz;nia.
Qed.
Theorem ice_payments u q e b c l I j :
 let z:=sizeD q (e-2) in let r:=snd (lin3h102_rows.iceRear (u-1) z (b mod 4)) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z (u-1) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 fundedDrop q e b (lin3h84_ice.iceFar (S u)) c l I j ->
 Fin r /\ exists v dst, exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 intros z r U Scale Size Top (Cap & Mid & Before).
 set (p:=u-1) in *.
 replace (S u) with (S (S p)) in Before by (unfold p;lia).
 destruct (lin3h102_exit.ice_exit q e p _ b j l c Scale Size Top Mid Before) as (dst & Path & Out).
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. cbv zeta in E. fold z in E.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D. cbv zeta in D. fold z in D.
 pose proof (cross_top _ _ _ b Scale Mid) as Ct. fold z in Ct.
 pose proof (crossed_residue (e-2) I b) as Res.
 destruct (train_band _ _ _ (proj1 Size) E) as (Lo & Hi).
 unfold lin3e403_walk.paid_out in Out. cbv zeta in Out. fold z in Out.
 set (J:=(valueD (e-2) I-Z.of_nat b)%Z) in *.
 set (t:=trv p (pairV z p J)) in *.
 set (y:=p+S z) in *.
 assert (Uy:u+z=y) by (unfold y,p;lia).
 pose proof (lin3e38_lvk.p4_lin y ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 pose proof (lin3e38_lvk.p4_lin p ltac:(destruct Size;lia)) as LinP. rewrite <-p4_eq in LinP.
 unfold r,lin3h102_rows.iceRear. cbv zeta. fold p y.
 unfold exitBand. rewrite Uy.
 destruct (Nat.eqb_spec (b mod 4) 1) as [One|Many];cbn [snd].
 - destruct Out as (X & -> & Price).
   assert (W:weightV J=2%Z) by (unfold weightV;rewrite Res,One;reflexivity).
   rewrite W in Hi.
   pose proof (one_low z p J (proj1 Size) ltac:(destruct Size as (_ & _ & A);exact A)
     ltac:(rewrite Res;exact One) Ct) as Low.
   assert (Py:p4 y=(4*p4 (p+z))%Z) by (unfold y;rewrite Nat.add_succ_r,fourS;reflexivity).
   split;[apply lin3e53_q3.Fin_fzV|].
   destruct X as [|v];[lia|]. exists v. eexists. split;[lia|].
   split;[exact Path|]. right. reflexivity.
 - destruct Out as (X & -> & Price).
   pose proof (tail_top z p J (proj1 Size) Ct ltac:(rewrite Res;exact Many)) as T. fold t y in T.
   change (S (2+y)) with (S (S (S y))) in Price. rewrite !fourS in Price.
   split;[apply finite_after|].
   exists (X-2). eexists. split;[lia|]. split;[exact Path|].
   left. eexists. split;[reflexivity|].
   replace (X-2+2) with X by lia.
   unfold died,lin3w_wipe.CHr,lin3e197_span.behind.
   replace (S (S y)-1) with (S y) by lia. reflexivity.
Qed.
End lin3i10_pay.

Module lin3f44_endv.
Import List lin3r_rules lin3e17_val lin3e107_cfold lin3e626_kind lin3e126_foldz lin3e133_vlife lin3e133_foldv lin3e93_sweep.
Definition wakesV s p Y g a :=
 forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep a W' G' /\
 cfgS s W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgS a W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS a W'+N.to_nat G'+length (fbVL p g)=n+clS s W+N.to_nat G+length (fzWL p Y (NV p+g)).
Lemma wakeV_join s p Y g a st :
 wakesV s p Y g a -> vtrainV a (dtsN p) (N.of_nat g)=Some st ->
 StepOKC s (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (length (fzWL p Y (NV p+g))) st.
Proof.
 intros Wk E W G Rp l n r.
 destruct (Wk W G Rp l n r) as (W1 & G1 & n1 & Rep1 & Run1 & Len1).
 destruct (lin3f79_base.vtrainV_ok _ _ _ _ E W1 G1 Rep1 l n1 r) as (W2 & G2 & n2 & Rep2 & Run2 & Len2).
 exists W2,G2,n2. split;[exact Rep2|]. split.
 - eapply evstep_trans;[exact Run1|].
   rewrite Nat2N.id,dts_dtsN in Run2. exact Run2.
 - rewrite fbVL_len in Len1. rewrite Nat2N.id in Len2. lia.
Qed.
Definition farOKd (kind:suffixKind) (kk:kd) :=
 match kind with
 | DeathTrain => kk<>KV
 | PlainB => kk=KE
 | FrozenV => kk=KE
 | _ => False
 end.
End lin3f44_endv.
