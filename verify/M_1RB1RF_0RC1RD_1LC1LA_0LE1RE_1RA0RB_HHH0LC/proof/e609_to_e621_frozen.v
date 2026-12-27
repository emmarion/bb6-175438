(* 9 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 e116_to_e208_marker e12_to_e17_bval e131_to_e197_turn e138_to_e758_atom e197_to_e213_contact e213_to_e220_choice
 e229_to_e233_mark e229_to_e302_slope e239_to_e506_start e30_to_e40_chk e51_to_e111_item e51_to_e93_frz e74_to_e196_spill e84_to_zq_form
 e86_to_e90_vfin e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e609_value.
Import lin3b1_jump lin3e136_gap lin3e17_any lin3k_phi lin3s7_blk lin3e82_word lin3e138_frz1c lin3e136_dv lin3e213_train lin3e609_zero lin3e93_sweep.
Lemma zero_length p : 1<=p ->
 length (fz1L p 0)=6*p+N.to_nat (cellsW (rearBlock p))+18.
Proof.
 intros P. set (X:=[pA]). assert (N:X<>[]) by discriminate. destruct (rearBlock_facts p P) as (_ & L & _).
 pose proof (zero_cost p X P N) as C.
 rewrite cl_P in C by (try discriminate;reflexivity).
 rewrite cl_V in C by (try reflexivity;assumption).
 change (hc [0]) with 3 in C. change (tlen (kT K1)) with 1 in C.
 unfold joinedWord in C. rewrite length_app,cellsW_app in C.
 cbn [length cellsW ccl] in C. rewrite L in C. lia.
Qed.
Definition jointValue p I :=
 (p4 p*(16*I+32)+4*Z.of_nat p+11-Z.of_nat (length (fz1L p 0)))%Z.
Lemma zero_value p X : 1<=p -> X<>[] ->
 Ew (joinedWord p X)=jointValue p (Ew X).
Proof.
 intros P N. destruct (rearBlock_facts p P) as (_ & L & _ & E).
 rewrite fourS in E. unfold jointValue,joinedWord.
 rewrite (zero_length p P).
 change (pC :: pA :: rearBlock p) with ([pC;pA] ++ rearBlock p).
 rewrite Ew_app,Ew_app,!length_app,L.
 change (Ew [pC;pA]) with 28%Z.
 replace (Z.of_nat (length [pC;pA]+p)) with (Z.of_nat p+2)%Z by (cbn [length];lia).
 rewrite Z.pow_add_r by lia. rewrite <-p4_eq.
 change (4^2)%Z with 16%Z. ring_simplify. lia.
Qed.
End lin3e609_value.

Module lin3e609_glue.
Import lin3r_rules lin3k_phi lin3e82_word lin3e107_cfold lin3e51_wakef lin3e138_frz1c lin3e609_zero lin3e609_value lin3e93_sweep.
Definition zeroState q p I : sst := (K1,[0],q+p+2,jointValue p I).
Theorem zero_fold q p I : 1<=p -> (0<=I)%Z -> bres I=0 ->
 StepOKC (KV,[0],q,I) (fun r=>fzB p ([S1] *> r)) (length (fz1L p 0)) (zeroState q p I).
Proof.
 intros P B H W G R l n r.
 assert (V:lval [0] q I=I).
 { unfold lval. rewrite H. change (hv [0]) with 0%Z. lia. }
 destruct (landingC KV [0] q I W G R ltac:(lia))
  as (X & N & L & E & D & Run). rewrite H in Run.
 destruct (Run l n (fz1L p 0 *> r)) as (a & Path & Mass).
 exists (joinedWord p X),0%N,a. split.
 - unfold zeroState,Rep. split.
   + unfold joinedWord. intro T. apply app_eq_nil in T. tauto.
   + split.
     * unfold joinedWord. rewrite length_app. cbn [length]. unfold rearBlock. rewrite blk_len. lia.
     * split;[reflexivity|]. unfold Eh. rewrite zero_value by assumption.
       rewrite D,V. change (hv [0]) with 0%Z. lia.
 - split.
   + change (cfgK KV [0] W l n ([S0]^^(N.to_nat G) *> fz1L p 0 *> r) -[tm]->*
       cfgK KV [0] X l a (fz1L p 0 *> r)) in Path.
     rewrite (zero_glue p X P N l a r) in Path.
     rewrite <- (fz1_L p 0 r) in Path. exact Path.
   + cbn [clS zeroState]. rewrite zero_cost by assumption. lia.
Qed.
End lin3e609_glue.

Module lin3e609_death.
Import lin3r_rules lin3e107_cfold lin3e51_wakef lin3e138_frz1c lin3e213_train lin3e401_first lin3e401_scale lin3e609_zero lin3e609_value lin3e609_glue
 lin3e136_fs lin3e402_end lin3e88_pure lin3e93_sweep.
Local Opaque p4 bres.
Lemma joint_room q p I : far_scale q p -> enoughV q p I ->
 (0<=I /\ 12*Z.of_nat (q+p+2)<=jointValue p I)%Z.
Proof.
 intros (A & U & B) (L & H & _).
 pose proof (four_pos p). rewrite !fourS in H.
 assert (K:(Z.of_nat (length (fz1L p 0))<=9*Z.of_nat p+18)%Z).
 { rewrite zero_length by lia.
   destruct (rearBlock_facts p ltac:(lia)) as (_ & V & _).
   pose proof (lin3e88_pure.cellsW_le (rearBlock p)). rewrite V in H1. lia. }
 assert (D:(0<=mqZ (Z.of_nat q))%Z) by (unfold mqZ;nia).
 assert (F:(32*p4 p<=p4 p*(16*I+32))%Z) by nia.
 unfold jointValue. lia.
Qed.
Definition zeroToken q p I B :=
 (Z.of_nat B+p4 p*(16*I+32)+p4 (S (q+p+2))-4*Z.of_nat q-1)%Z.
Theorem zero_death q p I W G l n :
 far_scale q p -> enoughV q p I -> bres I=0 -> Rep (KV,[0],q,I) W G ->
 exists X, cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S1] *> 0inf))
   -[tm]->+ died (p+S q) l X /\
 (Z.of_nat X=zeroToken q p I (n+cl KV [0%nat] W+N.to_nat G))%Z /\
 (p4 (S (S (p+S q)))<=Z.of_nat X-2)%Z.
Proof.
 intros Scale E M R.
 destruct (joint_room _ _ _ Scale E) as [P A].
 pose proof (zero_fold q p I ltac:(destruct Scale;lia) P M) as F.
 destruct (death_1_blank _ _ _ (q+p+2) (jointValue p I) ltac:(lia) 0 F
    ltac:(rewrite Nat2Z.inj_0,Z.mul_0_l,Z.add_0_r;exact A) W G R l n)
    as (X & Run & Price).
 replace (q+p+2-1) with (p+S q) in Run by lia.
 exists X. split;[exact Run|]. cbn [clS] in Price. split.
 - unfold zeroToken. unfold jointValue in Price. lia.
 - replace (S (p+S q)) with (q+p+2) by lia. lia.
Qed.
End lin3e609_death.

Module lin3e609_leaf.
Import lin3r_rules lin3e197_span lin3e213_train lin3e233_mark lin3e233_train lin3e242_fall lin3e366_train lin3e401_scale lin3e402_end lin3e403_walk
 lin3k_phi lin3w_wipe lin3e605_rear lin3e609_death lin3e394_odd lin3e605_split lin3e476_step lin3e96_ind lin3e93_sweep.
Definition deathCase (bare:bool) b := b mod 4=if bare then 0 else 1.
End lin3e609_leaf.

Module lin3e620_zero.
Import lin3e213_train lin3e214_end lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e93_sweep lin3e107_cfold lin3e609_death
 lin3e401_first lin3e620_ceil.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma zero_upper z p I B :
 enoughV z p I -> Z.of_nat B<=p4 (p+S z) ->
 zeroToken z p I B<=128*p4 (p+S z).
Proof.
 intros (_ & _ & H) C.
 pose proof (four_pos (S (S p))). pose proof (four_pos p). pose proof (four_pos (S z)).
 assert (D:p4 p*(16*I+32)<=p4 p*(48*p4 (S z))) by (apply Z.mul_le_mono_nonneg_l;lia).
 unfold zeroToken. replace (S (z+p+2)) with (S (S (p+S z))) by lia.
 replace (p4 p*(48*p4 (S z))) with (48*p4 (p+S z)) in D by (rewrite p4plus;ring).
 pose proof (four_pos (p+S z)). rewrite (fourS (S (p+S z))),(fourS (p+S z)). lia.
Qed.
Lemma price_zero q e p b I j W n g :
 let z:=sizeD q (e-2) in let y:=(p+S z)%nat in
 scales3 q (e-2) -> far_scale z p ->
 Z.of_nat j<=76*p4 q -> Z.of_nat b<=p4 (z3 q (e-2)) ->
 enoughV z p I ->
 Z.of_nat n+Z.of_nat (cl KV [0%nat] W)+Z.of_nat g=
 Z.of_nat (j+trainMass (S (S (e-2)))+14)+Z.of_nat b ->
 zeroToken z p I (n+cl KV [0%nat] W+N.to_nat (N.of_nat g))<=128*p4 y.
Proof.
 intros z y Scale Size Cap Top E L.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D.
 fold z y in D. apply zero_upper;[exact E|]. rewrite Nat2N.id. unfold y,z in *. rewrite !Nat2Z.inj_add in *. lia.
Qed.
End lin3e620_zero.

Module lin3e621_fund.
Import lin3e213_train lin3k_phi lin3e136_gap lin3e17_val lin3e107_cfold lin3e138_frz1c lin3e51_sweepv lin3e611_train lin3e93_sweep lin3e216_room
 lin3e609_zero lin3e107_cons lin3e618_counter lin3e38_lvk lin3e98_frz0 lin3e609_value lin3e88_pure.
Lemma risk_limit p q :
 10<=p -> 10<=q ->
 (Z.of_nat (24*Lp p+9*q+8)<=64*p4 (p+q) /\
 Z.of_nat (trainMass p+15)<=64*p4 (p+q) /\
 Z.of_nat (length (fz1L p (Nfz p+0)))<=64*p4 (p+q))%Z.
Proof.
 intros P Q.
 pose proof (compare_p4 p (p+q) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp p) as W. rewrite fourS in W.
 pose proof (mass_formula p).
 pose proof (frz_room0 p).
 assert (K:length (fz1L p 0)<=9*p+18).
 { rewrite zero_length by lia.
   destruct (rearBlock_facts p ltac:(lia)) as (_ & V & _).
   pose proof (lin3e88_pure.cellsW_le (rearBlock p)) as B. rewrite V in B. lia. }
 assert (F:length (fz1L p (Nfz p+0))=length (fz1L p 0)+Nfz p).
 { unfold fz1L. rewrite !length_app,!lin3e107_cons.len_p1. lia. }
 lia.
Qed.
Definition pricedWake q p s W G n :=
 (Z.of_nat (n+clS s W+N.to_nat G)<=128*p4 (p+q))%Z.
Lemma freeze_cap q p s W G n obj F v :
 10<=p -> 10<=q -> pricedWake q p s W G n ->
 Rep s W G -> StepOKC s obj (olen1 (OA (dtsN p) 0)) (KV,[],endSize q p,F) ->
 (Z.of_nat (S v)=Z.of_nat (n+clS s W+N.to_nat G+olen1 (OA (dtsN p) 0))+F-4*Z.of_nat (endSize q p))%Z ->
 (Z.of_nat v<=512*p4 (p+q))%Z.
Proof.
 intros P Q C R Step V.
 pose proof (counter_bound _ _ _ n _ _ _ _ _ _ R Step) as T.
 destruct (risk_limit _ _ P Q) as (_ & H & _).
 change (olen1 (OA (dtsN p) 0)) with (trainMass p+15) in V.
 unfold endSize in T. change (3+(p+q)) with (S (S (S (p+q)))) in T.
 rewrite !fourS in T. unfold pricedWake in C. lia.
Qed.
End lin3e621_fund.

Module lin3e613_gain.
Import lin3e216_room lin3e116_abs lin3e136_gap lin3e213_train lin3e214_end lin3e605_wake lin3e611_train lin3e612_contact lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
Import lin3r_rules lin3e213_train lin3e401_scale lin3e17_val lin3e107_cfold lin3e401_first lin3e605_wake lin3e116_abs lin3e51_sweepv lin3e138_life1
 lin3e136_fs lin3e611_train lin3e611_tail lin3e613_gain lin3e93_sweep lin3e612_contact lin3e621_fund lin3e612_guard.
Theorem capped_large_one q p I W G l n :
 64<=p -> far_scale q (S p) -> enoughV q (S p) I -> (4*I<=3*p4 (S q)+608)%Z -> Rep (KE,[],q,waiting q p I) W G ->
 pricedWake q p (KE,[],q,waiting q p I) W G n ->
 exists v, (p4 (S (S (p+q)))<=Z.of_nat v<=512*p4 (p+q))%Z /\
 cfgS (KE,[],q,waiting q p I) W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf)
  -[tm]->+ behindV (endSize q p) l v.
Proof.
 intros P A B H R Cap.
 pose proof (vobjXC_ok (KE,[],q,waiting q p I) (OA (dtsN p) 0) _ (after_one _ _ _ P A B)) as F.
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
 pose proof (vobjXC_ok (wakeState q p I) (OA (dtsN p) 0) _ (after_wake _ _ _ A B)) as F.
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
Import lin3r_rules lin3e213_train lin3e233_mark lin3e233_middle lin3e233_train lin3e366_train lin3e401_scale lin3e107_cfold lin3e605_wake
 lin3e605_rear lin3e605_split lin3e476_step lin3e472_return lin3e611_train lin3e611_tail lin3e610_bound lin3e93_sweep lin3e620_ceil lin3e621_contact
 lin3e612_contact lin3e621_fund lin3e621_train lin3e620_drop lin3e613_leaf.
Lemma sized_train u q e b c l a G :
 let p:=paySize u (b mod 4) in let z:=sizeD q (e-2) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z (farSize true u) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> b mod 4<>0 ->
 fundedDrop q e b (right_at true u) c l a G ->
 exists v,(p4 (S (S (p+z)))<=Z.of_nat v<=512*p4 (p+z))%Z /\
 c -[tm]->+ behindV (endSize z p) l v.
Proof.
 intros p z U Scale Size Top Case (j & Cap & M & Before).
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D. fold z in D.
 pose proof (enough_train _ _ _ _ _ Scale M Size Top) as E.
 pose proof (cross_top _ _ _ b Scale M) as H.
 unfold p,paySize. destruct (Nat.eqb_spec (b mod 4) 1) as [One|Many].
 - set (w:=u-2) in *.
   assert (J:farSize true u=S w) by (unfold farSize,w in *;lia).
   rewrite J in Size,E,D. destruct Before as (W & n & g & R & Eq & _ & _ & L).
   destruct (sized_one z w _ W _ l n U Size E (eq_trans (crossed_residue _ _ _) One) R)
     as (T & B & m & RepT & T0 & Path).
   assert (Cost:pricedWake z w (KE,[],z,waiting z w (valueD (e-2) (atOdd q a G)-Z.of_nat b)%Z) T B m).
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
   assert (Cost:pricedWake z w (wakeState z w (valueD (e-2) (atOdd q a G)-Z.of_nat b)%Z) W B m).
   { unfold pricedWake. pose proof (proj2 (proj2 (risk_limit w z (proj1 Size)
       ltac:(destruct Size as (A & _ & F);lia)))).
     replace (w+S z) with (S (w+z)) in D by lia. rewrite fourS in D.
     fold z in Mass. pose proof (four_pos (w+z)). lia. }
   destruct (capped_large_train z w _ W B l m Size E H R Cost) as (v & Price & Run).
   exists v. split;[exact Price|]. rewrite Eq in Path. exact (evstep_progress_trans _ _ _ _ Path Run).
Qed.
End lin3e621_frozen.
