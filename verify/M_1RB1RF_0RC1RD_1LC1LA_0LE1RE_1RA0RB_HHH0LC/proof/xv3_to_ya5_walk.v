(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi
 d40_to_r20_jumpc d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval
 e131_to_f44_vnil e17_to_e19_step e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice
 e239_to_e506_start e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e331_pack_to_pack e33_to_e115_p10 e38_to_e772_index
 e39_to_w08_pow e448_to_f23_slots e477_to_f03_head e51_to_e111_item e51_to_e93_frz e708_to_e709_stage e708_to_x04_series e714_to_x04_gap
 e732_to_v12_mid e741_to_v11_wordall e774_to_e775_short e774_to_xu8_good e775_law_to_law e775_to_w45_switch e775_to_xu2_fall e77_to_perf_ta
 e84_to_e714_step e84_to_zq_form exk_to_xt9_core f11_to_f80_f12_child f14_to_v07_marg f14_to_v16_word f15_to_w59_price m1_to_m2_reent v07_to_xb8_zeron
 v16_to_xt6_lser x48_to_xw8b_two xd0_to_zg_restnum xw2_to_xw2_room.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.

Module lin3xv3_num.
(* the numbers of a cascade with a small gap behind the train.
   gapSizeR   : 256 X^2 .. 40 p4 (upperP) cells, 3 mod 4 (CrossFour's `produced`, lin3f14_gap.cycle_band; the big gap of the other stops too);
   wordPriceR : the price of a frozen word of any size p behind the markers, both entries, lower bound p4 (P0K), which is all the register asks;
   dropsRearG : the markers vs, a gap g (0 mod 4) and the frozen word WOv(p+1), p = 2PK+2-length vs, priced by any Price;   dropsRearR : with wordPriceR. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3f11_walk lin3e37_lean
 lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep
 lin3xt6_core.
Local Notation rN := lin3e105_skel.rN.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition gapSizeR ka w := (256*(p4 (PK ka)*p4 (PK ka))<=Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3)%Z.
Definition wordPriceR ka p (rest:nat) :=
 bchkG p (N.of_nat rest)=true /\ (p4 (P0K ka)<=Z.of_N (N.of_nat rest-bneedG p)<=64*p4 (upperP ka))%Z /\
 rN (N.of_nat rest-bneedG p)=3 /\
 (lin3v07_zero.bnE p<=N.of_nat rest)%N /\ (p4 (P0K ka)<=Z.of_N (N.of_nat rest-lin3v07_zero.bnE p)<=64*p4 (upperP ka))%Z /\
 rN (N.of_nat rest-lin3v07_zero.bnE p)=3.
Definition dropsRearG (Price:nat->nat->Prop) ka (vs:list N) (g:N) p rest (R Rr:list run) :=
 p+length vs=2*PK ka+2 /\ P0K ka+1<=p /\ Forall (lin3e707_token.broad ka) vs /\ (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ rN g=0 /\
 den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den Rr 0inf /\ Price p rest.
Definition dropsRearR ka := dropsRearG (wordPriceR ka) ka.
End lin3xv3_num.

Module lin3xv3_price.
(* The bill behind the cascade at a small gap.  X = 4^PK.
   lin3xu2_fall.short_cost bounds the bill of the shorter child by 256 X^2; a stop CrossFour has only that much (`produced`, 256 X^2 .. 2048 X^2), so the word could not be paid.
   even_form : the bill exactly;  run_small : after at least one dropped marker 4^n |T| <= 2 X^2;  even_small : so the bill is at most 82 X^2.
   Numbers and tape. *)
Import lin3e772_index lin3e525_tick lin3e775_seed lin3xu2_fall lin3xu9_res lin3e775_mark lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump
 lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret
 lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end
 lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land
 lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path
 lin3e777_bill lin3xu2_seed lin3xu2_seek lin3xu9_mark lin3e213_pair lin3e223_place lin3e35_kap lin3xv3_num lin3xu9_price lin3xu2_core lin3e17_law
 lin3e775_law.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Lemma even_form q n T : (2<=q+n)%nat -> 15*shortE q n T= -(480*(scale n*T))+256*(scale n*scale n)-76.
Proof.
 intro H. unfold shortE,evenValue,afterValue. change (hdd true) with O.
 pose proof (cK_closed n) as EcK. pose proof (LpN_Z n) as EL. fold (scale (S n)) in EL,EcK.
 assert (E3:16^Z.of_nat (S n)=16*(scale n*scale n)).
 { unfold scale. change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia. replace (2 * Z.of_nat (S n)) with (Z.of_nat n + Z.of_nat n + 2) by lia. rewrite !Z.pow_add_r by lia. change (4 ^ 2) with 16. ring. }
 rewrite E3 in EcK. rewrite (scaleS n) in EcK,EL. rewrite (scaleS q).
 assert (E1:scale q*scale n=16*scale (q+n-2)).
 { rewrite <-scale_add. replace (q+n)%nat with (S (S (q+n-2))) at 1 by lia. rewrite !scaleS. ring. }
 assert (E4:scale n*(3*Z.of_N (LpN n))=scale n*(4*scale n-1)) by (rewrite EL;reflexivity).
 replace (scale n*(T+4*scale q+6*Z.of_N (LpN n)-6)) with (scale n*T+4*(scale q*scale n)+2*(scale n*(3*Z.of_N (LpN n)))-6*scale n) by ring.
 rewrite E1,E4. revert EcK. generalize (cK n) (scale (q+n-2)). intros c s EcK.
 replace (scale n*(4*scale n-1)) with (4*(scale n*scale n)-scale n) by ring. lia.
Qed.
Lemma seek_le n : forall T v,(fst (fst (seek n T v))<=n)%nat.
Proof. induction n as [|n IH];intros T v;cbn [seek];[apply Nat.le_refl|]. destruct (T<?0);[apply Nat.le_refl|]. exact (Nat.le_trans _ _ _ (IH _ _) (Nat.le_succ_diag_r n)). Qed.
(* at least one marker dropped: the product 4^n T is small, whichever size n is reached *)
Lemma run_small P x i ws q n T v : (S i<=P)%nat -> onStrip P (S i) x -> fallsTo P (S i) x ws q n T v -> -T<=8*scale P -> -(scale n*T)<=2*(scale P*scale P).
Proof.
 intros J [_ Slope] (_ & _ & _ & N & _ & _ & Eq) T8. pose proof (scale_pos P) as Xp. pose proof (scale_pos n) as Np.
 destruct (Nat.eq_dec n P) as [E|E].
 - assert (T2:-T<=2*scale P).
   { rewrite (raise_last (S i) P),Z.add_assoc in Slope by lia. replace (S (P-S i)) with (P-i)%nat in Slope by lia.
     pose proof (scale_mono (P-i) P ltac:(lia)) as M. unfold priceSeek in Eq. rewrite lowered_seed in Eq. set (x0:=lowStart P x+raise P (S i)) in *.
     destruct (Z_lt_le_dec x0 0) as [A|A].
     - rewrite (seek_neg P x0 _ A) in Eq. cbn [fst] in Eq. injection Eq as _ ->. lia.
     - exfalso. destruct P as [|u];[lia|]. cbn [seek] in Eq. rewrite (proj2 (Z.ltb_ge _ _) A) in Eq.
       match type of Eq with _=fst (seek _ ?a ?b) => pose proof (seek_le u a b) as Le end. rewrite <-Eq in Le. cbn [fst] in Le. lia. }
   subst n. rewrite <-Z.mul_opp_r. replace (2*(scale P*scale P)) with (scale P*(2*scale P)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
 - pose proof (scale_mono (S n) P ltac:(lia)) as M. rewrite scaleS in M. destruct (Z_lt_le_dec T 0) as [A|A].
   + rewrite <-Z.mul_opp_r. assert (scale n*(-T)<=scale n*(8*scale P)) by (apply Z.mul_le_mono_nonneg_l;lia).
     assert (4*scale n*(2*scale P)<=scale P*(2*scale P)) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
   + assert (0<=scale n*T) by (apply Z.mul_nonneg_nonneg;lia). assert (0<=scale P*scale P) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Lemma even_small P q n T : (2<=q+n)%nat -> (n<=P)%nat -> -(scale n*T)<=2*(scale P*scale P) -> shortE q n T<=82*(scale P*scale P).
Proof.
 intros H N A. pose proof (even_form q n T H) as E. pose proof (scale_mono n P N) as M. pose proof (scale_pos n) as Np.
 assert (scale n*scale n<=scale P*scale P) by (apply Z.mul_le_mono_nonneg;lia). lia.
Qed.
End lin3xv3_price.

Module lin3ya5_price.
(* The shorter child's word paid from one side, for any gap w behind the merge.  X = 4^PK.
   The register reads the frozen word from K1 (b = true, need bneedG) or from KE (b = false, need bnE, four times as much), never both; lin3xv3_num.wordPriceR asks for both.
   billB      : the exact bill of side b:  E + 8 L + 12 + 4^P0K <= w.
   payB_of_bill : that bill pays side b;  pay_both : both bills pay lin3xv3_num.wordPriceR.
   drop_walk  : from the shorter child to a Walk with j + 1 markers, for any price of the word (Pay: what the bill gives).
   bill_wide : 2 p4 (upperP) cells pay both sides;  bill_small : so do 256 X^2 cells once a marker is dropped;  fall_top : no drop, a negative start: n = P and T = 24 X - c.
   Numbers and tape. *)
Import lin3e772_index lin3e525_tick lin3e775_seed lin3xu2_fall lin3xu9_res lin3e775_mark lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump
 lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret
 lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end
 lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land
 lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path
 lin3e777_bill lin3xu2_seed lin3xu2_seek lin3xu9_mark lin3e213_pair lin3e223_place lin3e35_kap lin3xv3_num lin3xv3_price lin3xu9_price lin3xu2_core
 lin3e17_law lin3e775_law.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation p4_eq := lin3e93_sweep.p4_eq.
Local Notation bnE := lin3v07_zero.bnE.
Local Opaque KR.
Definition wordPriceB ka (b:bool) p (rest:nat) : Prop :=
 if b then bchkG p (N.of_nat rest)=true /\ p4 (P0K ka)<=Z.of_N (N.of_nat rest-bneedG p)<=64*p4 (upperP ka) /\ lin3e105_skel.rN (N.of_nat rest-bneedG p)=3%nat
 else (bnE p<=N.of_nat rest)%N /\ p4 (P0K ka)<=Z.of_N (N.of_nat rest-bnE p)<=64*p4 (upperP ka) /\ lin3e105_skel.rN (N.of_nat rest-bnE p)=3%nat.
Theorem price_side ka b p rest : wordPriceR ka p rest -> wordPriceB ka b p rest.
Proof. intros (A & B & C & D & E & F). destruct b;[exact (conj A (conj B C))|exact (conj D (conj E F))]. Qed.
Definition billB ka (b:bool) q n T (w:nat) : Prop := let p:=(q+n+2)%nat in
 shortE q n T+8*Z.of_N (LpN (if b then p-1 else p)%nat)+12+p4 (P0K ka)<=Z.of_nat w.
Theorem payB_of_bill ka b q n T i m w : let p:=(q+n+2)%nat in
 (2<=q+n)%nat -> T<=0 -> bill q n T true (T+scale (S q)) i m -> billB ka b q n T w -> 100<=p4 (upperP ka) -> Z.of_nat w<=40*p4 (upperP ka) -> Z.of_nat w mod 4=3 ->
 0<=shortCost q n T<=Z.of_nat w-4 /\ wordPriceB ka b p (Z.to_nat (Z.of_nat w-4-shortCost q n T)).
Proof.
 intros p Qn T0 Bi Bl Y0 W W4. unfold billB in Bl. cbv zeta in Bl. fold p in Bl.
 pose proof (cost_pos _ _ _ _ _ Bi) as S0. destruct (cost_sum q n T ltac:(lia)) as (C0 & Ce & C1 & C2). fold p in C0,Ce,C1,C2.
 pose proof (even_mod4 q n T) as Em. pose proof (even_form q n T Qn) as Ef.
 assert (E0:-6<=shortE q n T).
 { pose proof (scale_pos n) as Np. assert (A:0<= -(scale n*T)) by (rewrite <-Z.mul_opp_r;apply Z.mul_nonneg_nonneg;lia).
   assert (B:0<=scale n*scale n) by (apply Z.mul_nonneg_nonneg;lia). lia. }
 pose proof (p4_eq (P0K ka)) as P1. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(clear;lia) ltac:(clear;lia)) as P2.
 set (sc:=shortCost q n T) in *. set (E:=shortE q n T) in *.
 assert (Md:forall L,(Z.of_nat w-12-E-8*L) mod 4=3).
 { intro L. pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(clear;lia)) as D. rewrite W4 in D. pose proof (Z.div_mod E 4 ltac:(lia)) as D2. rewrite Em in D2.
   replace (Z.of_nat w-12-E-8*L) with (3+(Z.of_nat w/4-3-E/4-2*L)*4) by (clear - D2 E Ef W4;lia). rewrite Z.mod_add by lia. reflexivity. }
 set (rest:=Z.to_nat (Z.of_nat w-4-sc)). unfold wordPriceB. destruct b.
 - assert (Er:Z.of_nat rest=Z.of_nat w-4-sc) by (unfold rest;lia).
   assert (E1:Z.of_N (N.of_nat rest-bneedG p)=Z.of_nat w-12-E-8*Z.of_N (LpN (p-1))) by lia.
   split;[(clear - Bl C1 E E1 Em Er P1 S0 W4 p rest sc;lia)|]. split.
   { unfold lin3e126_foldz.bchkG. rewrite C0. rewrite (proj2 (Nat.leb_le 3 p)) by (unfold p;lia). rewrite (proj2 (N.leb_le _ _)) by (clear - Bl C1 E Em Er P1 W4 p rest sc;lia). reflexivity. }
   split;[rewrite E1;lia|]. apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod,E1;exact (Md _).
 - assert (Er:Z.of_nat rest=Z.of_nat w-4-sc) by (unfold rest;(clear - Bl C2 E Em P1 W4 p sc;lia)).
   assert (E2:Z.of_N (N.of_nat rest-bnE p)=Z.of_nat w-12-E-8*Z.of_N (LpN p)) by lia.
   split;[(clear - Bl C2 E E2 Em Er P1 S0 W4 p rest sc;lia)|]. split;[lia|]. split;[rewrite E2;(clear - Bl C2 Ce E E0 E2 Em Er W W4 Y0 p rest sc;lia)|]. apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod,E2;exact (Md _).
Qed.
Theorem pay_both ka q n T i m w : let p:=(q+n+2)%nat in
 (2<=q+n)%nat -> T<=0 -> bill q n T true (T+scale (S q)) i m -> (forall b,billB ka b q n T w) -> 100<=p4 (upperP ka) -> Z.of_nat w<=40*p4 (upperP ka) -> Z.of_nat w mod 4=3 ->
 0<=shortCost q n T<=Z.of_nat w-4 /\ wordPriceR ka p (Z.to_nat (Z.of_nat w-4-shortCost q n T)).
Proof.
 intros p Qn T0 Bi Bl Y0 W W4. destruct (payB_of_bill ka true q n T i m w Qn T0 Bi (Bl true) Y0 W W4) as (A & B1 & B2 & B3).
 destruct (payB_of_bill ka false q n T i m w Qn T0 Bi (Bl false) Y0 W W4) as (_ & C). exact (conj A (conj B1 (conj B2 (conj B3 C)))).
Qed.
Theorem drop_walk (Price:nat->nat->Prop) ka start j ws q n T v w (R:list run) : let P:=PK ka in let Y:=p4 (upperP ka) in
 (j<=P)%nat -> q=(P-j+(P-n))%nat -> (1<=n<=P)%nat -> (P<=2*n+3)%nat -> T<=-1 -> -T<=8*scale P -> T mod 4=0 -> 6<=v ->
 4096*(scale P*scale P)<=Y -> Z.of_nat P<=scale P -> 1000000<=scale P -> (4100<=w)%nat ->
 (forall i m,bill q n T true (T+scale (S q)) i m -> 0<=shortCost q n T<=Z.of_nat w-4 /\ Price (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T))) ->
 childOf start ws q n T v ->
 exists g p rest Rt,(p+j=2*P+2)%nat /\ p4 (P0K ka)<=Z.of_N g<=64*Y /\ lin3e105_skel.rN g=O /\
  den Rt 0inf=WOv (S p) *> [S0]^^rest *> den R 0inf /\ Price p rest /\
  forall l,start l (Dd *> [S0]^^w *> den R 0inf) -[tm]->+ Walk l (Z.to_N v::leftOf ws) (g+2)%N Rt.
Proof.
 intros P Y J Q N Nl T0 T8 Tm V6 Up PX XB W41 Pay (i & m & Bi & Run).
 destruct (gap_range ka j q n T J Q N Nl T0 T8 Tm Up PX XB) as (G & G4).
 assert (Pt:(2<=P)%nat) by (unfold P,PK;(clear;lia)).
 assert (Y1:1000000<=Y) by (assert (1*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;(clear - P XB;lia));(clear - P Up XB Y;lia)).
 destruct (Pay i m Bi) as (Sc0 & Wp).
 set (tk:=shortToken q n T) in *. set (sc:=shortCost q n T) in *.
 exists (Z.to_N (tk-2)),(q+n+2)%nat,(Z.to_nat (Z.of_nat w-4-sc)),(sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_nat w-4-sc))::R).
 pose proof (p4_eq (P0K ka)) as P1. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(clear;lia) ltac:(clear;lia)) as P2.
 split;[fold P;(clear - J N P Q;lia)|]. split;[rewrite Z2N.id;[fold Y in G;(clear - G Y tk;lia)|(clear - G G4 P1 tk;lia)]|]. split.
 { apply Nat2Z.inj. unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by (clear - G G4 P1 tk;lia). change (Z.of_N 4) with 4.
   pose proof (Z.div_mod tk 4 ltac:(clear;lia)) as D. rewrite G4 in D. replace (tk-2) with (tk/4*4) by (clear - D G4 tk;lia). apply Z.mod_mul. clear;lia. }
 split.
 { rewrite sRuns_den,lin3d40_bridge.den_cons1. replace (S (q+n+2)) with (q+n+3)%nat by lia. rewrite Z_N_nat. reflexivity. }
 split;[exact Wp|]. intro l.
 destruct (short_walk q n T v i m (N.of_nat w) (leftOf ws) l R Bi ltac:(clear - W41;lia) V6 ltac:(rewrite nat_N_Z;exact (proj2 Sc0))) as [_ Sw].
 specialize (Run (N.of_nat w) l (den R 0inf) ltac:(lia)). rewrite Nat2N.id in Run.
 refine (progress_trans _ _ _ _ Run _). fold tk sc in Sw. rewrite nat_N_Z in Sw.
 replace (Z.to_N (tk-2)+2)%N with (Z.to_N tk) by (clear - G G4 P1 tk;lia). exact Sw.
Qed.
(* The bill in the two strips, for a gap of 4096/15 X^2 cells (the fourth merge's `produced`): c = 15*chargeAt.  Side K1 pays below 460, side KE below 400; after a dropped marker both pay. *)
Definition sideTop (b:bool) : Z := if b then 460 else 400.
Lemma num_first XX X c p0 Lb E w aT (b:bool) : 1000000<=X -> 1000000*X<=XX -> 1<=p0<=X -> 32*(X*c)<=32*(sideTop b*XX)-32*X ->
 aT=32*(X*c)-11520*XX -> 15*E=aT+256*XX-76 -> 3*Lb=(if b then 16 else 64)*XX-1 -> 4096*XX<=15*w -> E+8*Lb+12+p0<=w.
Proof. intros. unfold sideTop in *. destruct b;lia. Qed.
Theorem bill_first ka b x ws q n T v (w:nat) : let P:=PK ka in
 fallsTo P 0 x ws q n T v -> -T<=8*scale P -> 15*chargeAt P x<sideTop b*scale P -> Z.of_nat P<=scale P -> 1000000<=scale P -> p4 (P0K ka)<=scale P ->
 4096*(scale P*scale P)<=15*Z.of_nat w -> billB ka b q n T w.
Proof.
 intros P (_ & _ & _ & N & Sum & _ & Eq) T8 C PX XB P0X W. unfold billB. cbv zeta. set (X:=scale P) in *.
 assert (Pt:(2<=P)%nat) by (unfold P,PK;lia).
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (even_form q n T ltac:(lia)) as Ef.
 pose proof (p4_eq (P0K ka)) as P1. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia)) as P2.
 set (L:=Z.of_N (LpN (if b then q+n+2-1 else q+n+2)%nat)).
 assert (HL:3*L=(if b then 16 else 64)*(X*X)-1).
 { unfold L. rewrite LpN_Z. fold (scale (S (if b then q+n+2-1 else q+n+2)%nat)). destruct b.
   - replace (S (q+n+2-1)) with (2+(P+P))%nat by lia. rewrite !scale_add. change (scale 2) with 16. fold X. lia.
   - replace (S (q+n+2)) with (3+(P+P))%nat by lia. rewrite !scale_add. change (scale 3) with 64. fold X. lia. }
 pose proof (scale_pos n) as Np.
 destruct (Nat.eq_dec n P) as [E|E].
 - assert (T2:T=lowStart P x).
   { unfold priceSeek in Eq. rewrite lowered_seed in Eq. cbn [raise] in Eq. rewrite Z.add_0_r in Eq. set (x0:=lowStart P x) in *.
     destruct (Z_lt_le_dec x0 0) as [A|A].
     - rewrite (seek_neg P x0 _ A) in Eq. cbn [fst] in Eq. injection Eq as _ ->. reflexivity.
     - exfalso. destruct P as [|u];[lia|]. cbn [seek] in Eq. rewrite (proj2 (Z.ltb_ge _ _) A) in Eq.
       match type of Eq with _=fst (seek _ ?a ?b) => pose proof (seek_le u a b) as Le end. rewrite <-Eq in Le. cbn [fst] in Le. lia. }
   subst n. rewrite T2 in Ef|-*. unfold lowStart in Ef|-*. fold X in Ef|-*. set (c:=chargeAt P x) in *.
   apply (num_first (X*X) X (15*c) (p4 (P0K ka)) L _ _ (-(480*(X*(24*X-c)))) b XB XX ltac:(lia));try assumption;try lia.
   assert (H:X*(15*c+1)<=X*(sideTop b*X)) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
 - pose proof (scale_mono (S n) P ltac:(lia)) as M. rewrite scaleS in M. fold X in M.
   assert (A1:4*scale n*(2*X)<=X*(2*X)) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (A2:scale n*(-T)<=scale n*(8*X)) by (apply Z.mul_le_mono_nonneg_l;lia). rewrite Z.mul_opp_r in A2.
   assert (A3:scale n*(4*scale n)<=scale n*X) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (A4:4*scale n*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
   destruct b;lia.
Qed.
Theorem bill_later ka b x i ws q n T v (w:nat) : let P:=PK ka in (S i<=P)%nat -> onStrip P (S i) x ->
 fallsTo P (S i) x ws q n T v -> -T<=8*scale P -> 1000000<=scale P -> p4 (P0K ka)<=scale P ->
 4096*(scale P*scale P)<=15*Z.of_nat w -> billB ka b q n T w.
Proof.
 intros P J Str F T8 XB P0X W. pose proof (run_small P x i _ _ _ _ _ J Str F T8) as Tn. destruct F as (_ & _ & _ & N & Sum & _ & _).
 assert (Pt:(2<=P)%nat) by (unfold P,PK;lia).
 pose proof (even_small P q n T ltac:(lia) ltac:(lia) Tn) as Es. unfold billB. cbv zeta. set (X:=scale P) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (HL:3*Z.of_N (LpN (if b then q+n+2-1 else q+n+2)%nat)<=16*(X*X)).
 { rewrite LpN_Z. fold (scale (S (if b then q+n+2-1 else q+n+2)%nat)).
   pose proof (scale_mono (S (if b then q+n+2-1 else q+n+2)%nat) (2+(P+P)) ltac:(destruct b;lia)) as M. rewrite !scale_add in M. change (scale 2) with 16 in M. fold X in M. lia. }
 lia.
Qed.
Lemma word_top P q n (b:bool) c : (q+n+c<=P+P)%nat -> (c<=1)%nat -> (1<=q+n)%nat -> 3*Z.of_N (LpN (if b then q+n+2-1 else q+n+2)%nat)<=(if c then 64 else 16)*(scale P*scale P).
Proof.
 intros H C N. rewrite LpN_Z. fold (scale (S (if b then q+n+2-1 else q+n+2)%nat)).
 pose proof (scale_mono (S (if b then q+n+2-1 else q+n+2)%nat) (3-c+(P+P)) ltac:(destruct b;lia)) as M. destruct c as [|[|c]];[| |exfalso;lia];
 cbn [Nat.sub] in M;rewrite !scale_add in M;change (scale 3) with 64 in M;change (scale 2) with 16 in M;lia.
Qed.
Theorem bill_wide ka q n T (w:nat) : let P:=PK ka in (2<=q+n<=P+P)%nat -> (n<=P)%nat -> -T<=8*scale P -> 1000000<=scale P -> p4 (P0K ka)<=scale P ->
 8192*(scale P*scale P)<=Z.of_nat w -> forall b,billB ka b q n T w.
Proof.
 intros P N Nn T8 XB P0X W b. unfold billB. cbv zeta. pose proof (word_top P q n b 0 ltac:(lia) ltac:(lia) ltac:(lia)) as L. cbv iota in L.
 pose proof (even_form q n T ltac:(lia)) as E. pose proof (scale_mono n P Nn) as M. pose proof (scale_pos n) as Np. set (X:=scale P) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia). assert (A:scale n*scale n<=X*X) by (apply Z.mul_le_mono_nonneg;lia).
 assert (B:scale n*(-T)<=8*(X*X)).
 { destruct (Z_lt_le_dec (-T) 0) as [S|S];[pose proof (Z.mul_nonneg_nonneg (scale n) (T) ltac:(lia) ltac:(lia));lia|]. replace (8*(X*X)) with (X*(8*X)) by ring. apply Z.mul_le_mono_nonneg;lia. }
 lia.
Qed.
Theorem bill_small ka q n T (w:nat) : let P:=PK ka in (2<=q+n<=P+P-1)%nat -> (n<=P)%nat -> -(scale n*T)<=2*(scale P*scale P) -> 1000000<=scale P -> p4 (P0K ka)<=scale P ->
 256*(scale P*scale P)<=Z.of_nat w -> forall b,billB ka b q n T w.
Proof.
 intros P N Nn Tn XB P0X W b. unfold billB. cbv zeta. pose proof (word_top P q n b 1 ltac:(lia) ltac:(lia) ltac:(lia)) as L. cbv iota in L.
 pose proof (even_small P q n T ltac:(lia) Nn Tn) as E. set (X:=scale P) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma fall_top P x ws q n T v : (1<=P)%nat -> 24*scale P<chargeAt P x -> fallsTo P 0 x ws q n T v -> n=P /\ T=24*scale P-chargeAt P x /\ q=P.
Proof.
 intros B C (_ & _ & _ & _ & Sum & _ & Eq). unfold priceSeek in Eq. rewrite lowered_seed in Eq. cbn [raise] in Eq. rewrite Z.add_0_r in Eq.
 destruct P as [|p];[lia|]. rewrite (seek_neg (S p) (lowStart (S p) x) _ ltac:(unfold lowStart;lia)) in Eq. cbn [fst] in Eq. injection Eq as -> ->. split;[reflexivity|]. split;[reflexivity|lia].
Qed.
End lin3ya5_price.

Module lin3xw2_walk.
(* From the finished trail through both frozen words, for any Route.
   to_word : series, markers and the gap g, up to the short word: the register stands on side b = lastSide f u (K1 with digit 1 - x, or KE with digit x),
   residue 0. The short word itself is lin3xx5_walk.rung_walkm. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3f11_walk lin3e37_lean
 lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep
 lin3xt6_core lin3xu4_walk lin3xw2_room.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3e714_reserve.margin.
Local Notation seriesW := lin3f11_walk.seriesW.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem to_word r k x f w0 t u n v vs p os g d0 :
 (p+length vs=2*PK k+2)%nat -> (P0K k+1<=p)%nat ->
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> Forall (broad k) vs -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 ->
 phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists qe obj len e1,StepB d0 obj len e1 /\ qe+t=w0+u*(PK k+3)+n+1+length vs+(if b then 0 else 1-x) /\
  (if b then margin (r+1) (p4 (upperP k)) K1 (1-x) qe 0 e1 else margin (r+1) (p4 (upperP k)) KE x qe 0 e1) /\
  (forall R,den (runsL k os (trailRuns (vs++[g]) R)) 0inf=obj (den R 0inf)).
Proof.
 intros Pj Pl X01 Xf R0 (R1 & Rc) K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Bv Bvs Bg Res D0.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 pose proof (offY_le x f u) as O2.
 destruct (series_walkY r k v n _ u _ x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w1 & xs & obj & len & Step & Lv & W1 & Bx & W0 & Eq).
 set (b:=lastSide f u) in *. 
 assert (Ob:offY x f u=if b then 2-x else 1-x).
 { destruct x as [|[|x]];[|reflexivity|exfalso;clear -X01;lia]. pose proof (Xf eq_refl) as Ef. unfold b,lastSide. rewrite Ef. cbn [offY]. unfold offM. destruct (Nat.even u);reflexivity. }
 rewrite Ob in W0. clear O2.
 assert (Bx2:Forall (broad k) (xs++v::vs)) by (apply Forall_app;split;[exact Bx|constructor;[exact Bv|exact Bvs]]).
 assert (Lx:length (xs++v::vs)=length xs+1+length vs) by (rewrite length_app;cbn [length];lia).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 pose proof (lin3f14_child.lift_ok r (upperP k) w1 R0 ltac:(lia)) as Lf.
 set (qe:=w1+(length xs+1+length vs)+(if b then 0 else 1)-(if b then 1-x else 0)) in *.
 assert (Qe:qe+t=w0+u*(PK k+3)+n+1+length vs+(if b then 0 else 1-x)) by (unfold qe;clear -W0 W1 X01 Mu4 W0l;destruct b;lia).
 assert (Ent:exists e1,vtrain d1 ((xs++v::vs)++[g])=Some e1 /\
   (if b then margin (r+1) (p4 (upperP k)) K1 (1-x) qe 0 e1 else margin (r+1) (p4 (upperP k)) KE x qe 0 e1)).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [leavingX] in Lv.
   - destruct (lin3x04_pass.gap_entryM r k b w1 (xs++v::vs) g (p4 (upperP k)) d1 R0 R1 K ltac:(clear -W1 Mu4 Big PKe W0l;lia) ltac:(rewrite Lx;clear -W0 Mu Mv Cl Sq W0h Tb PKe Pj;destruct b;lia) Bx2 Up Lf Bg Lv) as (e1 & V4 & Me).
     exists e1. split;[exact V4|]. rewrite Lx in Me.
     assert (Rs:lin3f12_gap.resM b (xs++v::vs) g=0) by (unfold lin3f12_gap.resM;destruct b;[destruct xs|];exact Res). rewrite Rs in Me.
     unfold qe. destruct b;[replace (w1+(length xs+1+length vs)+0-(1-0)) with (w1+(length xs+1+length vs)-1) by (clear;lia)|rewrite Nat.sub_0_r];exact Me.
   - destruct (lin3i39_walk.gap_entryR r k b w1 (xs++v::vs) g (p4 (upperP k)) d1 R0 R1 K ltac:(clear -W1 Mu4 Big PKe W0l;lia) ltac:(rewrite Lx;clear -W0 Mu Mv Cl Sq W0h Tb PKe Pj;destruct b;lia) Bx2 Up Lf Bg Lv) as (e1 & V4 & Me).
     exists e1. split;[exact V4|]. rewrite Lx in Me.
     assert (Rs:lin3i39_walk.resE b (xs++v::vs) g=0) by (unfold lin3i39_walk.resE;destruct b;[destruct xs|];exact Res). rewrite Rs in Me.
     unfold qe. unfold lin3i39_walk.entryR in Me. destruct b;[replace (w1+(length xs+1+length vs)+0-(1-1)) with (w1+(length xs+1+length vs)+0) by (clear;lia)|rewrite Nat.sub_0_r];exact Me. }
 destruct Ent as (e1 & V4 & Me).
 exists qe. do 2 eexists. exists e1. split;[exact (StepB_trans _ _ _ _ _ _ _ Step (trainB _ _ _ V4))|]. split;[exact Qe|]. split;[exact Me|].
 intro R. cbv beta. rewrite (Eq (trailRuns (vs++[g]) R)),trailRuns_den,markers.
 rewrite (map_app N.to_nat (xs++v::vs) [g]),(map_app N.to_nat vs [g]),(map_app N.to_nat xs (v::vs)),(map_app N.to_nat xs [v]). rewrite !lin3d31_child.trainR_app. reflexivity.
Qed.
End lin3xw2_walk.

Module lin3ya5_walk.
(* drops_walkB : the pass over the markers, the gap and the word, with the word priced from the side b = lastSide f u only.
   older_walkB : then the older frozen word WOv(2PK+4) with a payable gap G0; both head digits x (1 pinch, fold, line; 0 child). The register comes to it
   on K1, digit 1-x, residue 3, and leaves in KV, digit x, residue 3. A word paid from both sides (lin3xv3_num.wordPriceR) is the case
   lin3ya5_price.price_side. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3f11_walk lin3e37_lean
 lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep
 lin3xt6_core lin3xu4_walk lin3xv3_num lin3ya5_price.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3e714_reserve.margin.
Local Notation limit := lin3e714_train.limit.
Local Notation seriesW := lin3f11_walk.seriesW.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem drops_walkB r k x f w0 t u n v vs p os g rest d0 :
 (p+length vs=2*PK k+2)%nat -> (P0K k+1<=p)%nat ->
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> Forall (broad k) vs -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 -> wordPriceB k (lastSide f u) p rest ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+t=w0+u*(PK k+3)+n+(2*PK k+2)+3+(if lastSide f u then 0 else 1) /\
  margin (r+1) (p4 (upperP k)) K1 (1-x) q 3 e /\
  (forall R Rr,den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den Rr 0inf -> den (runsL k os (trailRuns (vs++[g]) R)) 0inf=obj (den Rr 0inf)).
Proof.
 intros Pj Pl X01 Xf R0 (R1 & Rc) K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Bv Bvs Bg Res Wp D0.
 set (cr:=N.of_nat rest) in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). clear - H;lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 destruct (lin3xw2_walk.to_word r k x f w0 t u n v vs p os g d0 Pj Pl X01 Xf R0 (conj R1 Rc) K Ser (conj U4 Ub) (conj N1 Tb) T8 (conj W0l W0h) Bv Bvs Bg Res D0)
   as (qe & obj & len & e1 & Step & Qe & Me & Eq). unfold wordPriceB in Wp. fold cr in Wp.
 set (b:=lastSide f u) in *.
 assert (Eb:qe+t<=w0+u*(PK k+3)+n+2+length vs) by (rewrite Qe;destruct b;clear -X01;lia).
 assert (Lim:qe+p+1<=limit (upperP k)).
 { unfold limit. rewrite Nat.pow_2_r,UPe. clear -Eb Mu Mv Tb Sq W0h PKe Pj. rewrite PKe in *. (clear - Eb Mu Pj Tb W0h qe; lia). }
 assert (Qc:qe+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. clear -Eb Mu Mv Tb Sq W0h PKe Pj. rewrite PKe in *. (clear - Eb Mu Pj Tb W0h qe; nia). }
 assert (Q66:66<=qe) by (clear -Qe Mu4 PKe Big W0l T8 N1;lia).
 assert (Bq:forall y,y<=qe+p+1 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. exact (small_cost (P0K k) y ltac:((clear - Big; lia)) ltac:((clear - Big Hy N1 PKe Qc Qe T8 U4 W0l qe; lia))). }
 pose proof (Bq qe ltac:(lia)) as V0. pose proof (Bq (qe+p) ltac:(lia)) as V1. pose proof (Bq (qe+p+1) ltac:(lia)) as V2.
 pose proof (compare_p4 (P0K k) (p-1) ltac:(lia)) as Cp.
 pose proof (compare_p4 (p-1) (upperP k) ltac:(lia)) as Cu.
 pose proof (compare_p4 (P0K k) p ltac:(lia)) as Cp2.
 pose proof (compare_p4 p (upperP k) ltac:(lia)) as Cu2.
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(lia)) as C0u.
 pose proof (LpN_Z (p-1)) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (LpN_Z p) as Lz2. rewrite <-p4_eq,fourS in Lz2.
 assert (W:exists len2 e q,StepB e1 (fun s=>lin3e51_wakef.fzB p ([S0]^^(N.to_nat cr) *> s)) len2 e /\ q=qe+p+2+(if b then 0 else x) /\ margin (r+1) (p4 (upperP k)) K1 (1-x) q 3 e).
 { destruct b.
   - destruct Wp as (Bc & (Clo & Chi) & C3). destruct (lin3v07_marg.short_word (r+1) (upperP k) p (1-x) qe 0 e1 cr R1 ltac:((clear - Big PKe Q66 UPe X01 qe; lia)) ltac:((clear - Big PKe Pj Pl Q66 UPe X01 qe; lia)) Q66 Lim
       ltac:((clear - B1 Clo Cp Lz Q66 V0 X01 cr qe; lia)) ltac:((clear - B1 C0u Cu Lz Q66 X01 qe; lia)) Bc ltac:((clear - B1 Chi Clo Q66 V1 X01 cr qe; lia)) (or_introl eq_refl) Me) as (e & E & Mf). rewrite C3 in Mf.
     do 3 eexists. split;[exact (lin3xu4_word.shortB _ _ _ _ E)|]. split;[reflexivity|]. rewrite Nat.add_0_r. exact Mf.
   - destruct Wp as (Oc & (Olo & Ohi) & O3). destruct x as [|[|x]];[| |exfalso;clear -X01;lia].
     + destruct (lin3xb8_zeron.zeroN_word (r+1) (upperP k) p qe e1 cr R1 ltac:((clear - Big PKe Q66 UPe qe; lia)) ltac:((clear - Big PKe Pj Pl Q66 UPe qe; lia)) ltac:((clear - Q66 qe; lia)) ltac:((clear - Lim qe; lia))
         ltac:((clear - B1 Cp2 Lz2 Olo Q66 V0 cr qe; lia)) ltac:((clear - B1 C0u Cu2 Lz2 Q66 qe; lia)) Oc ltac:((clear - B1 Ohi Olo Q66 V1 cr qe; lia)) Me) as (e & E & Mf). rewrite O3 in Mf.
       do 3 eexists. split;[exact (lin3xu4_word.zeroNB _ _ _ _ E)|]. split;[reflexivity|]. rewrite Nat.add_0_r. exact Mf.
     + destruct (lin3v07_zero.zero_word (r+1) (upperP k) p qe e1 cr R1 ltac:((clear - Big PKe Q66 UPe qe; lia)) ltac:((clear - Big PKe Pj Pl Q66 UPe qe; lia)) Q66 Lim
         ltac:((clear - B1 Cp2 Lz2 Olo Q66 V0 cr qe; lia)) ltac:((clear - B1 C0u Cu2 Lz2 Q66 qe; lia)) Oc ltac:((clear - B1 Ohi Olo Q66 V2 cr qe; lia)) Me) as (e & E & Mf). rewrite O3 in Mf.
       do 3 eexists. split;[exact (lin3xu4_word.zeroB _ _ _ _ E)|]. split;[reflexivity|]. replace (qe+p+2+1) with (qe+p+3) by (clear;lia). exact Mf. }
 destruct W as (len2 & e & q & Wd & Eqq & Mf).
 exists q. do 2 eexists. exists e. split;[exact (StepB_trans _ _ _ _ _ _ _ Step Wd)|].
 split;[clear -Eqq Qe X01 Pj;destruct b;lia|]. split;[exact Mf|].
 intros R Rr HR. cbv beta.
 assert (HF:den R 0inf=lin3e51_wakef.fzB p ([S0]^^(N.to_nat cr) *> den Rr 0inf)).
 { rewrite HR. unfold cr. rewrite Nat2N.id.
   apply lin3e77_real.WOv_fzB. clear - Big Pl;lia. }
 rewrite <-HF. exact (Eq R).
Qed.
Theorem older_walkB r k x f w0 t u n v vs p os g rest G0 d0 :
 (p+length vs=2*PK k+2)%nat -> (P0K k+1<=p)%nat -> x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> Forall (broad k) vs -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 -> wordPriceB k (lastSide f u) p rest ->
 lin3f15_child.rearPrice k G0 -> rN (N.of_nat G0-bneed (2*PK k+3))=3 ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+t+x=w0+u*(PK k+3)+n+4*PK k+12+(if lastSide f u then 0 else 1) /\
  margin (r+1) (p4 (upperP k)) KV x q 3 e /\
  (forall R Rr,den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den (lin3f01_enter.olderRuns k G0 Rr) 0inf -> den (runsL k os (trailRuns (vs++[g]) R)) 0inf=obj (den Rr 0inf)).
Proof.
 intros Pj Pl X01 Xf R0 R1 K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Bv Bvs Bg Res Wp (Bc & Clo & Chi) Rs D0.
 destruct (drops_walkB r k x f w0 t u n v vs p os g rest d0 Pj Pl X01 Xf R0 R1 K Ser (conj U4 Ub) (conj N1 Tb) T8 (conj W0l W0h) Bv Bvs Bg Res Wp D0)
  as (q & obj & len & e & Step & Q & Me & Eq). destruct R1 as (R1 & _). clear Wp.
 set (b:=if lastSide f u then 0 else 1) in *. assert (B1:b<=1) by (unfold b;destruct (lastSide f u);lia). clearbody b.
 destruct (large_scale k K) as (Big & B2 & B3).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 set (p2:=2*PK k+3) in *.
 assert (Lim:q+p2+1<=limit (upperP k)).
 { unfold limit. rewrite Nat.pow_2_r,UPe. unfold p2. rewrite PKe in *. clear -Q Mu Tb Sq W0h B1. nia. }
 assert (Qc:q+p2+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p2. rewrite PKe in *. clear -Q Mu Tb Sq W0h B1. nia. }
 assert (Bq:forall y,y<=q+p2+1 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. exact (small_cost (P0K k) y ltac:(clear - Big;lia) ltac:(clear - B2 Bg Clo Hy Qc p2;lia)). }
 pose proof (LpN_Z p2) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p2 ltac:(unfold p2;(clear - Big PKe;lia))) as Cp.
 pose proof (compare_p4 p2 (upperP k) ltac:(unfold p2;lia)) as Cu.
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(lia)) as C0.
 pose proof (Bq q ltac:(clear - p2;lia)) as V0. pose proof (Bq (q+p2) ltac:(lia)) as V2. pose proof (Bq (q+p2+1) ltac:(lia)) as V3.
 assert (W:exists e2,vitemV e (Bword (PK k) (N.of_nat G0))=Some e2 /\ margin (r+1) (p4 (upperP k)) KV x (q+p2+4-x) 3 e2).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [Nat.sub] in Me.
   - pose proof (lin3x04_pass.frozen_entryM (r+1) (upperP k) (PK k) true q 3 e (N.of_nat G0)) as Fe. cbv zeta in Fe. fold p2 in Fe.
     destruct (Fe R1 ltac:((clear - Big PKe UPe; lia)) ltac:(unfold p2;(clear - Big PKe UPe; lia)) ltac:(clear -Q W0l Big PKe T8 Mu4;(clear - Big Mu4 PKe Q T8 W0l; lia)) Lim ltac:((clear - B2 Cp Lz V0 p2; lia)) ltac:((clear - B2 C0 Cu Lz p2; lia)) Bc ltac:((clear - B2 C0 Clo V2 p2; lia)) ltac:((clear - B2 C0 Chi Clo V3 p2; lia)) (conj (or_introl eq_refl) Me)) as (e2 & E2 & M2).
     rewrite Rs in M2. exists e2. split;[exact E2|]. rewrite Nat.sub_0_r. exact M2.
   - pose proof (lin3v04_frozen.frozen_entry (r+1) (upperP k) (PK k) true q 3 e (N.of_nat G0)) as Fe. cbv zeta in Fe. fold p2 in Fe.
     destruct (Fe R1 ltac:((clear - Big PKe UPe; lia)) ltac:(unfold p2;(clear - Big PKe UPe; lia)) ltac:(clear -Q W0l Big PKe T8 Mu4;(clear - Big Mu4 PKe Q T8 W0l; lia)) Lim ltac:((clear - B2 Cp Lz V0 p2; lia)) ltac:((clear - B2 C0 Cu Lz p2; lia)) Bc ltac:((clear - B2 C0 Clo V2 p2; lia)) ltac:((clear - B2 C0 Chi Clo V3 p2; lia)) (conj (or_introl eq_refl) Me)) as (e2 & E2 & M2).
     rewrite Rs in M2. exists e2. split;[exact E2|]. replace (q+p2+4-1) with (q+p2+3) by (clear;lia). exact M2. }
 destruct W as (e2 & E2 & M2).
 exists (q+p2+4-x). do 2 eexists. exists e2. split;[exact (StepB_trans _ _ _ _ _ _ _ Step (itemB _ _ _ E2))|].
 split;[unfold p2;clear -Q X01;lia|]. split;[exact M2|].
 intros R Rr HR. rewrite (Eq R _ HR). f_equal. exact (lin3f15_child.older_item k G0 Rr).
Qed.
End lin3ya5_walk.
