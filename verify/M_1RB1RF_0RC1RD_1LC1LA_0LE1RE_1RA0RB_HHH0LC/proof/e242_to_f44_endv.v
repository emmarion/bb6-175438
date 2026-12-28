(* 39 former files, each a module of its old name. *)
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
 lin3w_wipe lin3e609_death lin3e605_split lin3e476_step lin3e96_ind lin3e93_sweep lin3e609_leaf lin3e620_drop lin3e620_ceil lin3e620_zero.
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
 - destruct Before as (W & n & g & R & Eq & _ & _ & L).
   pose proof (enough_train _ _ _ _ _ Scale Mid Far Top) as V.
   destruct (zero_death _ _ _ W _ l n Far V (eq_trans (crossed_residue _ _ _) Case) R)
    as (X & Run & Pay & Price).
   rewrite Nat2N.id in Run. fold y in Price,Run.
   exists X. split.
   + rewrite Eq. unfold died in Run. unfold exit4,lin3w_wipe.CHr,lin3e197_span.behind.
     replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) in Run by lia. exact Run.
   + split;[pose proof (four_pos (S (S y)));lia|]. split;[exact Price|].
     rewrite Pay. exact (price_zero q e p b _ j W n g Scale Far Cap Top V L).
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
 lin3e476_step lin3e96_ind lin3e402_gate lin3e402_band lin3e610_bound lin3e394_cross lin3e17_val lin3e107_cfold lin3e116_abs lin3e401_first lin3e38_lvk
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

Module lin3e612_guard.
Import lin3e136_gap lin3e17_val lin3e116_abs lin3e213_train lin3e401_scale lin3e401_first lin3e51_sweepv lin3e93_sweep lin3e612_contact lin3e612_bound
 lin3e611_train.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma waiting_bound q p I : (64<=p)%nat -> far_scale q (S p) -> enoughV q (S p) I ->
 56*p4 p<=waiting q p I /\ 16*Z.of_nat q+26<=p4 p.
Proof.
 intros P (_ & Q & _) (_ & _ & H). pose proof (p4_Lp p) as A.
 pose proof (mvn_margin q p P Q) as B.
 rewrite (fourS (S (S p))),(fourS (S p)),(fourS p),(fourS q) in H.
 rewrite fourS in A. unfold waiting. split;lia.
Qed.
Lemma after_one q p I : (64<=p)%nat -> far_scale q (S p) -> enoughV q (S p) I ->
 vobj (KE,[],q,waiting q p I) (OA (dtsN p) 0)=Some (KV,[],endSize q p,(64*trv p (waiting q p I)+80)).
Proof.
 intros P A E. pose proof (waiting_bound _ _ _ P A E) as [U Y].
 apply plain_train;[lia|exact U|right;exact Y].
Qed.
End lin3e612_guard.

Module lin3e613_gain.
Import lin3e216_room lin3e116_abs lin3e136_gap lin3e213_train lin3e214_end lin3e605_wake lin3e611_train lin3e612_contact lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma high_margin q p :
 (10<=p)%nat -> (p+6<=q)%nat ->
 4096*p4 p<=p4 q /\ 1000*(Z.of_nat p+1)<=p4 p.
Proof.
 intros P L. pose proof (compare_p4 (6+p) q ltac:(lia)) as H.
 rewrite p4plus in H. change (p4 6) with 4096 in H.
 split;[lia|]. pose proof (scale_square _ P). nia.
Qed.
Lemma high_start q p I :
 (10<=p)%nat -> (p+6<=q)%nat -> 4*I<=3*p4 (S q)+608 ->
 p4 q<=3*waiting q p I /\ p4 q<=3*residueValue q p I.
Proof.
 intros P L H. destruct (high_margin _ _ P L).
 pose proof (p4_Lp p) as C. rewrite fourS in H,C.
 unfold waiting,residueValue,wakeValue. split;lia.
Qed.
Lemma wide_gain a b j t :
 1<=a -> 4096*a<=b -> b<=3*j ->
 15*t=15*a*(j+2)-8*a*a-22 ->
 16*a*b+12*a<=64*t+80.
Proof.
 intros A B J F.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) B) as L.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) J) as U.
 ring_simplify in L. ring_simplify in U. ring_simplify in F. lia.
Qed.
Theorem high_gain q p j :
 (10<=p)%nat -> (p+6<=q<=3*(p+1))%nat -> p4 q<=3*j ->
 p4 (S (S (p+q)))+12*Z.of_nat (endSize q p)<=64*trv p j+80.
Proof.
 intros P (L & U) J. destruct (high_margin _ _ P L) as [H D].
 pose proof (wide_gain (p4 p) (p4 q) j (trv p j) ltac:(pose proof (four_pos p);lia) H J (trv_formula p j)) as W.
 rewrite !fourS,p4plus. unfold endSize. lia.
Qed.
End lin3e613_gain.

Module lin3e621_train.
Import lin3r_rules lin3e213_train lin3e401_scale lin3e17_val lin3e401_first lin3e605_wake lin3e116_abs lin3e51_sweepv lin3e138_life1 lin3e136_fs
 lin3e611_train lin3e611_tail lin3e613_gain lin3e93_sweep lin3e612_contact lin3e621_fund lin3e612_guard.
Theorem capped_large_one q p I W G l n :
 64<=p -> far_scale q (S p) -> enoughV q (S p) I -> (4*I<=3*p4 (S q)+608)%Z -> Rep (KE,[],q,waiting q p I) W G ->
 pricedWake q p (KE,[],q,waiting q p I) W G n ->
 exists v, (p4 (S (S (p+q)))<=Z.of_nat v<=512*p4 (p+q))%Z /\
 cfgS (KE,[],q,waiting q p I) W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf)
  -[tm]->+ behindV (endSize q p) l v.
Proof.
 intros P A B H R Cap.
 pose proof (lin3f79_base.vobjXC_ok (KE,[],q,waiting q p I) (OA (dtsN p) 0) _ (after_one _ _ _ P A B)) as F.
 pose proof A as (_ & U & L).
 pose proof (proj1 (high_start q p I ltac:(lia) ltac:(lia) H)) as T.
 pose proof (high_gain q p _ ltac:(lia) ltac:(lia) T) as V.
 pose proof (four_pos (S (S (p+q)))).
 assert (Y:3<=endSize q p) by (unfold endSize;lia).
 destruct (freeze_V_blank _ _ _ (endSize q p) (64*trv p (waiting q p I)+80)%Z
    ltac:(lia) F ltac:(lia) W G R l [] n) as ([|v] & Path & E);[lia|].
 exists v. split.
 - split;[lia|]. exact (freeze_cap q p _ _ _ _ _ _ _ ltac:(lia) ltac:(lia) Cap R F E).
 - unfold fbehind1. rewrite dts_train by (destruct A;lia). exact Path.
Qed.
Lemma capped_large_train q p I W G l n :
 far_scale q p -> enoughV q p I -> (4*I<=3*p4 (S q)+608)%Z -> Rep (wakeState q p I) W G ->
 pricedWake q p (wakeState q p I) W G n ->
 exists v, (p4 (S (S (p+q)))<=Z.of_nat v<=512*p4 (p+q))%Z /\
 cfgS (wakeState q p I) W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf)
  -[tm]->+ behindV (endSize q p) l v.
Proof.
 intros A B C R Cap.
 pose proof (lin3f79_base.vobjXC_ok (wakeState q p I) (OA (dtsN p) 0) _ (after_wake _ _ _ A B)) as F.
 pose proof A as (P & U & L).
 pose proof (proj2 (high_start q p I P L C)) as T.
 pose proof (high_gain q p _ P ltac:(lia) T) as V. fold (endValue q p I) in V.
 pose proof (four_pos (S (S (p+q)))).
 assert (Y:3<=endSize q p) by (unfold endSize;lia).
 destruct (freeze_V_blank _ _ _ (endSize q p) (endValue q p I)
    ltac:(lia) F ltac:(lia) W G R l [] n) as ([|v] & Path & E);[lia|].
 exists v. split.
 - split;[lia|]. exact (freeze_cap q p _ _ _ _ _ _ _ ltac:(lia) ltac:(lia) Cap R F E).
 - unfold fbehind1. rewrite dts_train by (destruct A;lia). exact Path.
Qed.
End lin3e621_train.

Module lin3e621_frozen.
Import lin3r_rules lin3e213_train lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e107_cfold lin3e605_wake lin3e605_rear lin3e605_split
 lin3e476_step lin3e472_return lin3e611_train lin3e611_tail lin3e610_bound lin3e93_sweep lin3e620_ceil lin3e621_contact lin3e612_contact lin3e621_fund
 lin3e621_train lin3e620_drop lin3e613_leaf.
Lemma sized_train u q e b c l I j :
 let p:=paySize u (b mod 4) in let z:=sizeD q (e-2) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z (farSize true u) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> b mod 4<>0 ->
 fundedDrop q e b (right_at true u) c l I j ->
 exists v,(p4 (S (S (p+z)))<=Z.of_nat v<=512*p4 (p+z))%Z /\
 c -[tm]->+ behindV (endSize z p) l v.
Proof.
 intros p z U Scale Size Top Case (Cap & M & Before).
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D. fold z in D.
 pose proof (enough_train _ _ _ _ _ Scale M Size Top) as E.
 pose proof (cross_top _ _ _ b Scale M) as H.
 unfold p,paySize. destruct (Nat.eqb_spec (b mod 4) 1) as [One|Many].
 - set (w:=u-2) in *.
   assert (J:farSize true u=S w) by (unfold farSize,w in *;lia).
   rewrite J in Size,E,D. destruct Before as (W & n & g & R & Eq & _ & _ & L).
   destruct (sized_one z w _ W _ l n U Size E (eq_trans (crossed_residue _ _ _) One) R)
     as (T & B & m & RepT & T0 & Path).
   assert (Cost:pricedWake z w (KE,[],z,waiting z w (valueD (e-2) I-Z.of_nat b)%Z) T B m).
   { unfold pricedWake. cbn [clS]. rewrite Nat2N.id in T0.
     pose proof (proj1 (risk_limit w z ltac:(lia) ltac:(destruct Size as (_ & _ & A);lia))).
     replace (S w+S z) with (S (S (w+z))) in D by lia. rewrite !fourS in D.
     pose proof (four_pos (w+z)). rewrite !Nat2Z.inj_add in L. lia. }
   destruct (capped_large_one z w _ T B l m U Size E H RepT Cost) as (v & Price & Run).
   exists v. split;[exact Price|]. rewrite Eq. rewrite Nat2N.id in Path.
   unfold right_at,frozen_tail. replace (u-1) with (S w) by exact (eq_sym J).
   exact (evstep_progress_trans _ _ _ _ Path Run).
 - set (w:=farSize true u) in *.
   destruct (take_one q e w b c l _ j Scale Size Top ltac:(lia) M Before)
    as (dst & Path & W & B & m & _ & _ & R & Mass & Eq).
   assert (Cost:pricedWake z w (wakeState z w (valueD (e-2) I-Z.of_nat b)%Z) W B m).
   { unfold pricedWake. pose proof (proj2 (proj2 (risk_limit w z (proj1 Size)
       ltac:(destruct Size as (A & _ & F);lia)))).
     replace (w+S z) with (S (w+z)) in D by lia. rewrite fourS in D.
     fold z in Mass. pose proof (four_pos (w+z)). lia. }
   destruct (capped_large_train z w _ W B l m Size E H R Cost) as (v & Price & Run).
   exists v. split;[exact Price|]. rewrite Eq in Path. exact (evstep_progress_trans _ _ _ _ Path Run).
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
 Fin r /\ exists v dst, 1<=v /\ exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 intros z p r U Scale Size Top D. unfold r,exitRear.
 destruct (Nat.eqb_spec (b mod 4) (if bare then 0 else 1)) as [Case|Case].
 - destruct (death_token bare u q e b c l I j Scale ltac:(lia) Size Top Case D)
    as (X & Path & Low & L & H).
   split;[apply finite_after|]. exists (X-2). eexists. split;[lia|]. split.
   + fold z p in L,H. pose proof (four_pos (p+S z)).
     apply (band_limit _ _ _ (p+S z) (S (S (p+S z))));try (unfold p,farSize;destruct bare;lia).
     rewrite Nat2Z.inj_sub by lia. lia.
   + split;[exact Path|]. left. eexists. split;[reflexivity|].
     replace (X-2+2) with X by lia. reflexivity.
 - destruct bare.
   + destruct (sized_train u q e b c l I j U Scale Size Top Case D) as (v & [L H] & Path).
     split;[apply lin3e53_q3.Fin_fzV|].
     exists v. eexists. split;[pose proof (four_pos (S (S (paySize u (b mod 4)+z))));fold z in L;lia|].
     split.
     * eapply band_limit;[| |exact (conj L H)];unfold paySize;destruct (Nat.eqb (b mod 4) 1);unfold z;lia.
     * split;[exact Path|]. right. reflexivity.
   + destruct D as (Cap & Mid & Before).
     destruct (marker_class u q e b c l I j Scale ltac:(lia) Size Top Case Cap Mid Before)
       as (v & Path & Low & (L & H) & _).
     split;[apply lin3e59_chain.Fin_fzB;exists (@nil run);reflexivity|].
     exists v. eexists. split;[exact Low|]. split.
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
Theorem shift_exit o n Fb Q s m Bs v Rt z c :
 let ka:=level n in
 roomAtO o n Q -> carryData ka (indexO o Q+8) (S (S (countO o Q))) s m -> ge2 Bs ->
 exitForm (ls (freeLeftO o n Fb Q) (btoks Bs)) v (den Rt 0inf) c ->
 gapsR Bs ([S0]^^v *> den Rt 0inf)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst, c -[tm]->+ dst /\ freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka Room Data Ge [(tail & E & ->)| ->] Gap.
 - rewrite E in Gap.
   apply (shift_tokenO o n Fb Q s m Bs (v+2) tail Rt z Room Data Ge ltac:(lia)).
   replace (v+2-2) with v by lia. exact Gap.
 - apply (shift_roomO o n Fb Q s m Bs (repeat Tp (S v)) _ Rt z Room Data Ge eq_refl).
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
 lin3e82_tok lin3e213_train lin3e9_inv lin3m2_ahalf lin3e234_fall lin3e233_end lin3e233_mark lin3e233_train lin3e233_middle lin3e93_sweep.
Definition paidG p := Z.to_nat (p4 p).
Lemma paidG_eq p : Z.of_nat (paidG p)=p4 p.
Proof. unfold paidG. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos p);lia]. Qed.
Definition evenValueG q p I b := (-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma room_any q p I b W Z v :
 let f:=3+z3 q p in let V:=evenValueG q p I b in let g:=N.to_nat Z+(b-paidG p) in
 scales3 q p -> middle q I -> (16*p4 f<=Z.of_nat b)%Z ->
 Rep (after3 q p I (paidG p)) W Z ->
 data KE [] f V (full KE [] W v g) W v g /\
 (8*p4 f<=base f-V-Z.of_nat (cOv f))%Z.
Proof.
 intros f V g A M H (X & L & _ & E).
 destruct (train3_range q p I A M) as (_ & B & J).
 destruct (end3_price q p A) as (_ & D).
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paidG p)+Z.of_N Z)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=S (S (S z))) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 pose proof (paidG_eq p) as U.
 assert (R:(p4 f=64*p4 z)%Z) by (rewrite F,!fourS;lia).
 pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 unfold evenValueG in V. fold z in V.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
Definition evenRemainG q p I b :=
 Z.to_nat (base (3+z3 q p)-evenValueG q p I b-Z.of_nat (cOv (3+z3 q p))).
Theorem down_any q p I b W Z v :
 let f:=3+z3 q p in
 let V:=evenValueG q p I b in let g:=N.to_nat Z+(b-paidG p) in
 let B:=full KE [] W v g in let t:=evenRemainG q p I b in
 scales3 q p -> middle q I -> (16*p4 f<=Z.of_nat b)%Z -> Rep (after3 q p I (paidG p)) W Z ->
 forall l Bs r, exists a, (2<=a)%N /\ (8*p4 f<=Z.of_nat t)%Z /\
 (Z.of_N a=5+Z.of_nat B+V+lin3e190_merge.bias [] f tE)%Z /\
 cfgS (after3 q p I (paidG p)) W (ls l (btoks Bs)) v ([S0]^^(N.to_nat Z) *> [S0]^^(b-paidG p) *> r)
 -[tm]->+ overflow3 l Bs f a t r.
Proof.
 intros f V g B t Sc M H R l Bs r.
 destruct (room_any q p I b W Z v Sc M H R) as (D & A). fold f V g B in D,A.
 destruct (discard KE [] f V B W v g (ls l (btoks Bs)) r ltac:(discriminate) D)
  as (s & m & h & _ & J & Y & U & Run).
 pose proof (four_pos f).
 destruct (even_fall f s m h V B J Y U ltac:(lia)) as (X & L & T).
 eexists. split;[exact L|]. split.
 - unfold t,evenRemainG. fold f V. lia.
 - split;[exact X|]. rewrite <-zsplit.
   exact (evstep_progress_trans _ _ _ _ Run (T l Bs r)).
Qed.
End lin3h09_down.

Module lin3e247_value.
Import List lin3e233_mark lin3e233_train lin3e233_end lin3e233_middle lin3r_rules lin3e190_merge lin3e82_tok lin3e213_contact lin3e247_paid lin3e249_guard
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
 unfold rest5. rewrite <-zsplit. exists W,(N.of_nat (N.to_nat G+(b-paid4 p))),u.
 split;[|rewrite Nat2N.id;split;reflexivity].
 split;[exact X|]. split;[exact L|]. split;[exact K|].
 change (Eh [] W=(signal5 q p I (paid4 p)+Z.of_N G)%Z) in E.
 unfold signal5 in *. pose proof (paid4_eq p). lia.
Qed.
End lin3e247_value.

Module lin3h10_exit.
Import List lin3e233_end lin3e233_word lin3e107_cfold lin3e213_contact lin3m2_ahalf lin3b1_jump lin3r_rules lin3e197_span lin3b2_rle lin3c3_marker lin3t_round
 lin3e233_middle lin3e233_pass lin3e233_train lin3e233_mark lin3e213_train lin3e38_lvk lin3h09_down lin3e82_tok lin3e93_sweep.
Lemma paid_any q I B p b v Rt c l :
 scales3 q p -> paidG p<=b ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 lin3e233_middle.middle q I -> holding (firstOdd q I) B l (den Rt 0inf) c ->
 exists dst, c -[tm]->* dst /\
 holding (after3 q p I (paidG p)) (B+olen1 (lastObj p (paidG p))) l
    ([S0]^^(b-paidG p) *> v) dst.
Proof.
 intros A Paid E M Start.
 assert (Right:mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> v)=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 rewrite <-Right,tail_any in Start.
 pose proof (lin3f79_base.vobjXC_ok _ _ _ (end3 q p I (paidG p) A M
    (Z.eq_le_incl _ _ (eq_sym (paidG_eq p))))) as Step.
 destruct (pass_word _ _ _ _ _ l _ c Step Start) as (dst & Run & End).
 exists dst. exact (conj Run End).
Qed.
Definition amount5 p b B := B+olen1 (lastObj p (paidG p))+(b-paidG p).
Lemma spend_any q p I b : scales3 q p -> lin3e233_middle.middle q I -> evenRemainG q p I b<=b.
Proof.
 intros F M.
 pose proof (proj2 (proj2 (train3_range _ _ _ F M))) as A.
 set (z:=z3 q p) in *.
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z,z3;destruct F;lia)) as J.
 rewrite <-p4_eq in J. pose proof (base_range (3+z)).
 cbv zeta in A. unfold evenRemainG,evenValueG. fold z. assert (2<=z) by (unfold z,z3;lia). lia.
Qed.
Lemma reserve_any q p I b : scales3 q p -> lin3e233_middle.middle q I ->
 (Z.of_nat b-8*p4 (3+z3 q p)<=Z.of_nat (evenRemainG q p I b))%Z.
Proof.
 intros F M.
 pose proof (proj1 (proj2 (train3_range _ _ _ F M))) as A.
 set (z:=z3 q p) in *.
 pose proof (base_range (3+z)) as C.
 pose proof (proj1 (cOv_spec (3+z))) as O.
 assert (Y:(p4 (3+z)=64*p4 z)%Z).
 { change (p4 (S (S (S z)))=64*p4 z)%Z. rewrite !fourS. lia. }
 pose proof (lin3e38_lvk.p4_lin (3+z) ltac:(unfold z,z3;lia)) as J. rewrite <-p4_eq in J.
 pose proof (four_pos z).
 cbv zeta in A. unfold evenRemainG,evenValueG. fold z. lia.
Qed.
End lin3h10_exit.

Module lin3h11_token.
Import List lin3e626_leaf lin3e213_contact lin3r_rules lin3r_round lin3t_round lin3b2_rle lin3c3_marker lin3e9_inv lin3e41_tow lin3e93_sweep lin3e107_cfold
 lin3e190_merge lin3e221_loop lin3e223_place lin3e227_relay lin3e233_end lin3e233_mark lin3e233_middle lin3e233_pass lin3e233_train lin3e279_rows
 lin3e281_clear lin3e526_stop lin3e582_cap lin3e621_exit lin3e625_shift lin3h05_origin lin3h07_young lin3h08_path lin3h09_down lin3h10_exit.
Definition exitToken q p I B :=
 (Z.of_nat (B+olen1 (lastObj p (paidG p)))-p4 p-43-32*train3 p I+128*p4 (z3 q p)
  +lin3e190_merge.bias [] (3+z3 q p) tE)%Z.
Definition tokT ds ss r p := exitToken (lin3e279_rows.child_size ds) p (leafReading ds ss r) (leafMass ds ss r).
Definition gapT ds ss r p b := evenRemainG (lin3e279_rows.child_size ds) p (leafReading ds ss r) b.

(* After paying the last object, both gap cases inherit the same
   register, its mass bound and the return through all preceding rows. *)
Theorem paid_stop n Fb R Q d ds row t c p b tail :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=child_size (d::ds) in let I:=leafReading (d::ds) (row::t) rr in
 let B:=leafMass (d::ds) (row::t) rr in let l:=freeLeftT n Fb Q in
 dP d=upperP ka -> scales3 q p -> paidG p<=b -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 mk6 *> lin3e197_span.behind (S (S p)) b tail=den R 0inf ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 lin3e233_middle.middle q I /\ (Z.of_nat B<=8*p4 q)%Z /\
 exists Bs mid,
 holding (after3 q p I (paidG p)) (B+olen1 (lastObj p (paidG p))) (ls l (btoks Bs))
    ([S0]^^(b-paidG p) *> tail) mid /\
 forall T a out, (2<=a)%N -> mid -[tm]->+ out ->
 exitForm (ls l (btoks Bs)) (N.to_nat (a-2)) (den T 0inf) out ->
 exists dst, c -[tm]->+ dst /\
 freeAtT n Fb T (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr q I B l E Scale Paid Room H Rear Free.
 pose proof (mass_short ka 1 d ds row t rr ltac:(unfold ka,level;lia) E H) as Bound.
 destruct (path_stopT n Fb R Q d ds row t c E H Free)
   as (src & Path & u & x & Carry & Bs & Ge & (Mid & St) & Gap).
 destruct (paid_any q I B p b tail R src (ls l (btoks Bs)) Scale Paid Rear Mid St)
   as (mid & Run & Hit).
 split;[exact Mid|]. split;[exact Bound|]. exists Bs,mid. split;[exact Hit|].
 intros T a out Two End Exit.
 specialize (Gap (N.to_nat (a-2)) T (upperP ka)).
 replace (N.of_nat (N.to_nat (a-2)+2)) with a in Gap by (clear - Two;lia).
 destruct (shift_exit true n Fb Q u x Bs _ T _ out Room Carry Ge Exit Gap) as (dst & Move & Next).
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
Definition irrFar n Fb (death:bool) s g tail Q z c :=
 Fin tail /\ exists R, farSide death s g tail R /\ freeAtT n Fb R Q z c.
End lin3h09_side.

Module lin3e242_exit.
Import List lin3r_rules lin3e98_frz0 lin3e213_contact lin3e240_guard lin3m2_ahalf lin3e240_finish lin3e240_pass lin3e242_limit lin3e242_fall
 lin3e82_tok lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition output4 q p D B g l tail dst :=
 let e:=finalSize q p in
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 dst=exit4 e l y b tail.
Theorem through_plain q p D B g l tail c :
 let e:=finalSize q p in
 scales4 q p -> plain_ready q p (value q D) -> (32*p4 e<=Z.of_nat g)%Z ->
 holding (KE,[],q,value q D) B l (WOv (S p) *> [S0]^^g *> tail) c ->
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 c -[tm]->+ exit4 e l y b tail.
Proof.
 intros e H M G R.
 pose proof (proj1 (proj1 (far4 _ _ _ g H M G))) as E.
 destruct (pass4 q p D B l ([S0]^^(g-Nfz p) *> tail) c H M) as (d & A & Y).
 { rewrite <-zsplit. replace (Nfz p+(g-Nfz p)) with g by lia. exact R. }
 destruct (finish4 q p D B g l tail d H M G Y) as (y & b & L & U & Walk).
 exists y,b. exact (conj L (conj U (evstep_progress_trans _ _ _ _ A Walk))).
Qed.
Theorem through4 q p D B g l tail :
 scales4 q p -> (32*p4 (finalSize q p)<=Z.of_nat g)%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z -> ready q D B ->
 exists dst, point q D B l (WOv (S p) *> [S0]^^g *> tail) -[tm]->+ dst /\
 output4 q p D B g l tail dst.
Proof.
 intros H G Band R.
 pose proof (wake_band q D ltac:(destruct H;lia) (proj1 Band) (proj2 Band)) as M.
 destruct (through_plain _ _ D B g l tail _ H (ready4 _ _ _ H M) G
   (point_holds q D B l _ ltac:(destruct H;lia) R)) as (y & b & L & U & Walk).
 eexists. split;[exact Walk|]. exists y,b. exact (conj L (conj U eq_refl)).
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
 lin3e242_fall lin3e242_limit lin3e539_limit lin3e93_sweep.
Local Open Scope Z_scope.
Lemma credit_mass q p D B : credit4 q p D B=credit4 q p D 0+Z.of_nat B.
Proof. unfold credit4. cbv zeta. rewrite !Nat2Z.inj_add. cbn [Nat.add]. lia. Qed.
Theorem frozen_upper C p x v :
 let q:=PEof C in let h:=lin3e306_descend.left_gap C v in
 RegA C -> 0<=x -> 4*x<=4^Z.of_nat C -> scales4 q p -> contact_info C x v ->
 credit4 q p (lin3e306_gap.deficit C x h) (contact_mass C x h)<=11*p4 (finalSize q p).
Proof.
 intros q h R A B S0a [[D U] _]. fold q h in D,U.
 pose proof (point_bound C x h R A B D) as M. fold q in M.
 pose proof (lin3e240_guard.wake_band q _ ltac:(destruct S0a;lia) D U) as W.
 pose proof (credit_upper q p _ 0 S0a W ltac:(pose proof (four_pos q);lia)) as T.
 pose proof (compare_p4 (S (S (S (S q)))) (finalSize q p) ltac:(unfold finalSize,scales4 in *;lia)) as G.
 rewrite !fourS in G. rewrite credit_mass. lia.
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
Theorem frozen_stepT n Fb Q ds ss C x v c p g tail :
 let ka:=level n in let r:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=PEof C in let e:=finalSize q p in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 let y:=Z.to_nat (credit4 q p D B) in let b:=Z.to_nat (rest4 q p D g) in
 roomAtO true n Q -> scales4 q p -> (32*p4 e<=Z.of_nat g)%Z ->
 drives (upperP ka) ds ss r C x v ->
 irrFar n Fb false (S p) g tail Q (zoneT ds ss [loose C v]) c ->
 (RegA C -> (0<=x)%Z -> (4*x<=4^Z.of_nat C)%Z -> strongPrice (S (p+q)) y) /\
 exists dst, c -[tm]->* dst /\ irrFar n Fb true e b tail (S Q) (refill ds ss r y) dst /\
 b<=g /\ (Z.of_nat g-16*p4 e<=Z.of_nat b)%Z.
Proof.
 intros ka r q e D B y0 b0 Room Scale Far D0 (F & R & Eq & Free).
 unfold y0,b0,farSide in *.
 destruct (open_upT _ _ _ _ _ _ Free) as (s & m & Y0 & Data & A1 & B1 & ->).
 destruct (D0 s m Y0 A1 B1 (freeLeftT n Fb Q) R) as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 destruct (through4 q p D B g (ls (freeLeftT n Fb Q) (btoks Bs)) tail Scale Far Band Ready)
   as (out & Run & y & b & Yv & Bv & ->).
 rewrite Eq in Run. unfold contact_at in E. fold q D B in E. rewrite <-E in Run.
 destruct (store_death e b tail F) as (T & Store).
 specialize (Gap y T (upperP ka)). rewrite <-Store in Gap.
 destruct (shift_tokenO true n Fb Q s m Bs y (lin3e197_span.behind e b tail) T _ Room Data Ge
    (token_height (S (p+q)) y (proj2 Yv)) Gap)
   as (dst & Path & Out).
 assert (Res:b<=g /\ (Z.of_nat g-16*p4 e<=Z.of_nat b)%Z).
 { pose proof (lin3e240_guard.wake_band q D ltac:(destruct Scale;lia) (proj1 Band) (proj2 Band)) as M.
   assert (L:(Z.of_nat g-16*p4 e<=rest4 q p D g /\ rest4 q p D g<=Z.of_nat g)%Z)
     by exact (frozen_reserve q p (value q D) g Scale M Far).
   rewrite <-(proj1 Bv) in L. clear - L. lia. }
 fold q D B in Yv,Bv.
 split.
 - intros Reg X0 X1. pose proof (frozen_upper C p x v Reg X0 X1 Scale (conj Band Ready)) as Hi.
   change (credit4 q p D B<=11*p4 e)%Z in Hi.
   destruct Yv as [Y Low]. rewrite Y in Low.
   unfold strongPrice,e,finalSize in *. change (2+(p+q)) with (S (S (p+q))) in *.
   rewrite fourS in Hi,Low |- *. pose proof (four_pos (S (p+q))) as Pos. clear - Hi Low Pos. lia.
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
   replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) by lia. reflexivity.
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
 assert (G:(lin3e190_merge.bias [] (final5 z) tE= -4*Z.of_nat (final5 z)-8)%Z).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 unfold token5,endV5 in E. fold z in E. rewrite G in E.
 unfold final5,word5 in E. lia.
Qed.
End lin3e250_token.

Module lin3e631_death.
Import lin3r_rules lin3d25_train lin3e213_train lin3e51_wake lin3r_round lin3w_wipe lin3e626_kind lin3e203_train lin3e201_wake lin3d28_dd
 lin3e107_cfold lin3e136_fs lin3e197_span lin3e13_turn lin3e52_even lin3e82_word lin3e292_return lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma death_markers p :
 suffix DeathTrain p=trainR (dts (S (S p))) (Dd *> 0inf).
Proof.
 unfold suffix,lin3e197_span.behind.
 replace (S (S p)-1) with (S p) by lia.
 fold (back1 (S p) 0 0inf). rewrite train_id by lia. rewrite dts_dtsN. reflexivity.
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
 destruct (freeze_V_blank _ _ _ (3+z) _ ltac:(lia) (vendC_ok _ _ _ _ F) ltac:(lia)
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
Import lin3e628_ratio lin3e626_kind.
Section Far.
Definition evenKind s :=
 match s with DeathTrain=>FrozenV | PlainB=>DeathTrain | FrozenV=>PlainB | _=>s end.
Definition evenWidth s p q := p+q+match s with DeathTrain=>3 | _=>1 end.
Definition widthBudget s p q n := stableSize s p q /\ p+6+n<=q.
End Far.
End lin3e631_shape.

Module lin3e631_frozen.
(* The ordinary marker and the child behind a short gap arrive at the
   same register. Keep the exact price where a later row will read it. *)
Import List lin3r_rules lin3b2_rle lin3e93_sweep lin3e213_contact lin3e213_train lin3e242_limit lin3e249_guard lin3e249_fall lin3e249_room lin3e250_token
 lin3e38_lvk lin3m2_ahalf lin3e77_real lin3e25_body lin3e610_shift lin3e621_exit lin3e625_walk lin3e626_kind lin3e631_shape lin3e631_death lin3e631_price
 lin3h23_wordb.
Definition evenAmount s q v D B a :=
 match s with
 | DeathTrain => (p4 (v+q+3)<=Z.of_N a<=11*p4 (v+q+3))%Z
 | PlainB => (p4 (finalSize q v)<=Z.of_N a<=11*p4 (finalSize q v))%Z
 | FrozenV => Z.of_N a=token5 q v D B /\
              (p4 (v+q)<=Z.of_N (a-2) /\ Z.of_N a<=64*p4 (v+q))%Z
 | Swept _ => False
 end.

Section Far. Context {ic:lin3e476_step.Far}.
Lemma finish_even s q v D B l c :
 let r:=suffix (evenKind s) (evenWidth s (v-1) q) in
 (match s with Swept _=>False | _=>True end) ->
 scales5 q v -> within5 q (value q D) -> (Z.of_nat B<=256*p4 q)%Z ->
 holding (KE,[],q,value q D) B l (suffix s (v-1)) c ->
 Fin r /\ exists a dst, (2<=a)%N /\ evenAmount s q v D B a /\
 c -[tm]->+ dst /\ exitForm l (N.to_nat (a-2)) r dst.
Proof.
 intros r Inside K Band Bound Start.
 pose proof K as ((V & L & U) & Big).
 unfold r,evenWidth. destruct s;[contradiction| | |].
 - rewrite death_markers in Start. replace (S (v-1)) with v in Start by lia.
   pose proof (p4_lin q ltac:(lia)) as F. rewrite <-p4_eq in F.
   pose proof (p4_lin v ltac:(lia)) as P. rewrite <-p4_eq in P.
   pose proof (gapZ v) as G. rewrite fourS in G.
   assert (Reserve:(p4 (S v)+16*Z.of_nat q+24<=value q D)%Z)
     by (rewrite fourS;destruct Band;lia).
   destruct (through_KE _ _ _ _ _ _ _ _ Reserve ltac:(replace (S v-1) with v by lia;lia) Start)
     as (last & Step & Tail).
   destruct (death_finish q (S v) D _ _ _ ltac:(lia) Tail) as (a & Two & Price & End).
   pose proof (hitT_upper _ _ _ _ _ K Band Bound Price) as Paid.
   cbn [evenKind suffix]. replace (S (S (v-1+q+3))) with (3+(S v+q)) by lia.
   split;[apply lin3e53_q3.Fin_fzV|]. exists (N.of_nat a). eexists. split;[lia|].
   split;[cbn [evenAmount];rewrite nat_N_Z;exact Paid|].
   split;[exact (evstep_progress_trans _ _ _ _ Step End)|].
   replace (N.to_nat (N.of_nat a-2)) with (a-2) by lia. apply plain_exit. exact Two.
 - cbn [suffix] in Start. replace (S (v-1)) with v in Start by lia.
   rewrite <-(WOv_fzB v 0inf ltac:(lia)) in Start.
   destruct (overflowB q v D B l c K Band Start) as (y & (Eq & Low) & End).
   pose proof (hitB_upper _ _ _ _ K Band Bound) as High.
   pose proof (token_height (S (v+q)) y Low) as Two.
   cbn [evenKind suffix]. replace (S (S (v-1+q+1))) with (finalSize q v) by (unfold finalSize;lia).
   split;[apply lin3e409_rows.finite_after|]. exists (N.of_nat y). eexists. split;[lia|].
   split;[cbn [evenAmount];rewrite nat_N_Z;lia|]. split;[exact (End 0)|].
   left. eexists. split;[reflexivity|].
   replace (N.to_nat (N.of_nat y-2)+2) with y by lia. reflexivity.
 - cbn [suffix] in Start. replace (S (v-1)) with v in Start by lia.
   destruct (overflowV q v D B l c K Band Start) as (a & Two & Eq & End).
   assert (R:suffix (evenKind FrozenV) (v-1+q+1)=WOv (final5 (v+q)) *> 0inf).
   { change (final5 (v+q)) with (S (S (v+q))). rewrite WOv_fzB by lia.
     replace (v-1+q+1) with (v+q) by lia. reflexivity. }
   rewrite R. split;[apply Fin_app;exists (@nil run);reflexivity|].
   exists a. eexists. split;[exact Two|].
   split;[exact (conj Eq (token5_band _ _ _ _ _ K Band Bound Eq))|].
   split;[exact End|]. rewrite N2Nat.inj_sub. apply plain_exit. lia.
Qed.
End Far.
End lin3e631_frozen.

Module lin3e630_loss.
Import lin3e213_train lin3e214_end lin3e227_upper lin3e230_cost lin3e230_tight lin3e288_reserve lin3e297_threshold lin3e34_tr lin3e42_fast lin3e9_inv
 lin3e9_unit lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope.
Lemma strict_loss P G a b :
 RegA P -> 0<Z.of_N G -> 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 Z.of_N G-4096*p4 (P+P)<=thirdGap P (save P G a b)<Z.of_N G.
Proof.
 intros R G0 A Y B U. destruct (cost_child P R) as (_ & I0 & C).
 pose proof (cost_merge _ _ R U) as M.
 destruct (costs_positive P (proj1 R)) as [K T].
 pose proof (merge_floor _ _ R B) as V.
 pose proof (four_pos (P+P)) as Pos.
 rewrite <-p4_eq in Y. pose proof (compare_p4 P (P+P) ltac:(lia)) as W.
 rewrite p4plus in V,Pos,W |- *.
 unfold thirdGap,save,hold,gz. cbv zeta. unfold MRof in M,V.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 lia.
Qed.
End lin3e630_loss.

Module lin3e630_band.
Import lin3e20_zone lin3e213_train lin3e214_end lin3e229_hit lin3e230_cost lin3e274_return lin3e288_reserve lin3e297_interval lin3e297_threshold
 lin3e299_loose lin3e42_fast lin3e525_tick lin3e536_flow lin3e630_loss lin3e626_kind lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque thirdGap save.
Lemma direct_seed P p v a b x g :
 let C:=Pnx P in let q:=S C in let gf:=save P (N.of_nat v) a b in
 RegA P -> (20<=p)%nat -> (p+6<=q)%nat -> payBand p q v ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 p4 q<=2*thirdGap P gf /\ narrowSeed C (further P x g gf).
Proof.
 intros C q gf R L U [Y B] A J D T H V.
 assert (W:64*p4 q<=p4 (p+q)).
 { pose proof (compare_p4 (3+q) (p+q) ltac:(lia)) as F.
   rewrite p4plus in F. change (p4 3) with 64 in F. exact F. }
 assert (M:65536*p4 (p+q)<=p4 (PEof C)).
 { pose proof (compare_p4 (8+(p+q)) (PEof C) ltac:(unfold PEof;lia)) as F.
   rewrite p4plus in F. change (p4 8) with 65536 in F. exact F. }
 pose proof (four_pos q).
 pose proof (strict_loss P (N.of_nat v) a b R ltac:(lia) A J D T) as Z0.
 fold gf in Z0. rewrite p4plus in Z0.
 pose proof (lin3e274_return.next_scale P) as E. fold C q in E.
 pose proof (bill_interval _ _ _ R H V) as F. fold C q in F.
 pose proof (toll_room C (proj2 (proj2 R))) as S0. fold q in S0.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as K.
 unfold further,narrowSeed. lia.
Qed.
End lin3e630_band.

Module lin3e739_bound.
Import lin3e20_zone lin3e213_train lin3e214_end lin3e229_hit lin3e274_return lin3e288_reserve lin3e297_interval lin3e299_loose lin3e42_fast lin3e525_tick
 lin3e630_loss lin3e626_kind lin3e227_upper lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque tollL save.
Lemma loose_lower P p v a b x g :
 let C:=Pnx P in let q:=S C in let gf:=save P (N.of_nat v) a b in
 RegA P -> (20<=p)%nat -> payBand p q v ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 p4 C<=further P x g gf-tollL C.
Proof.
 intros C q gf R L [Y B] A J D T H V.
 assert (W:64*p4 q<=p4 (p+q)).
 { pose proof (compare_p4 (3+q) (p+q) ltac:(lia)) as F.
   rewrite p4plus in F. change (p4 3) with 64 in F. exact F. }
 pose proof (four_pos q).
 pose proof (strict_loss P (N.of_nat v) a b R ltac:(lia) A J D T) as Z0.
 fold gf in Z0. rewrite p4plus in Z0.
 pose proof (lin3e274_return.next_scale P) as E. fold C q in E.
 pose proof (bill_interval _ _ _ R H V) as F. fold C q in F.
 pose proof (toll_room C (proj2 (proj2 R))) as S0. fold q in S0.
 pose proof (compare_p4 C q ltac:(unfold q;lia)). unfold further. lia.
Qed.
End lin3e739_bound.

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
 Fin r /\ exists v dst, 1<=v /\ exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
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
   destruct X as [|v];[lia|]. exists v. eexists. split;[lia|]. split;[lia|].
   split;[exact Path|]. right. reflexivity.
 - destruct Out as (X & -> & Price).
   pose proof (tail_top z p J (proj1 Size) Ct ltac:(rewrite Res;exact Many)) as T. fold t y in T.
   change (S (2+y)) with (S (S (S y))) in Price. rewrite !fourS in Price.
   split;[apply finite_after|].
   exists (X-2). eexists. split;[lia|]. split;[lia|]. split;[exact Path|].
   left. eexists. split;[reflexivity|].
   replace (X-2+2) with X by lia.
   unfold died,lin3w_wipe.CHr,lin3e197_span.behind.
   replace (S (S y)-1) with (S y) by lia. replace (6*Lp (S y)+2) with (S (S (6*Lp (S y)))) by lia. reflexivity.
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
 wakesV s p Y g a -> vobjZ a (ZV (dtsN p) (N.of_nat g))=Some st ->
 StepOKC s (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (length (fzWL p Y (NV p+g))) st.
Proof.
 intros Wk E W G Rp l n r.
 destruct (Wk W G Rp l n r) as (W1 & G1 & n1 & Rep1 & Run1 & Len1).
 destruct (lin3f79_base.vobjZC_ok _ _ _ E W1 G1 Rep1 l n1 r) as (W2 & G2 & n2 & Rep2 & Run2 & Len2).
 exists W2,G2,n2. split;[exact Rep2|]. split.
 - eapply evstep_trans;[exact Run1|].
   cbn [objZ] in Run2. rewrite Nat2N.id,dts_dtsN in Run2. exact Run2.
 - rewrite fbVL_len in Len1. cbn [olenZ1] in Len2. rewrite Nat2N.id in Len2. lia.
Qed.
Definition farOKd (kind:suffixKind) (kk:kd) :=
 match kind with
 | DeathTrain => kk<>KV
 | PlainB => kk=KE
 | FrozenV => kk=KE
 | _ => False
 end.
End lin3f44_endv.
