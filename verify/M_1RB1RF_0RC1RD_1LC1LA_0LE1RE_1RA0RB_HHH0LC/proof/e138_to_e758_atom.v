(* 46 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c1_to_z09_fold c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d31_to_e16_pi d40_to_r20_jumpc e105_to_e608_balance e106_to_e194_cut e111_to_e612_bound e116_to_e208_marker e126_to_e402_gate e12_to_e17_bval
 e131_to_e197_turn e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e224_to_e483_uniform e229_to_e233_mark
 e229_to_e302_slope e22_to_e122_dig e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e27_to_e28_merge e27_to_e38_up e292_to_e624_price e30_to_e40_chk e38_to_e579_speed e39_to_e365_tight e39_to_w08_pow e48_to_e88_norm e491_to_e706_join
 e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e714_to_x04_gap e74_to_e196_spill e79_to_e455_front e82_to_e456_cap e82_to_e90_run e84_to_zq_form
 e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res e93_to_e612_life e98_to_e240_wake m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e138_frz1.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_wakef
 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e131_frzv3.
Section Frz1V3.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Theorem frozen1_V_g23_law_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> fzB p ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> lin3e138_life1.fbehind1 p g r).
Proof. exact (objV_g23_hd _ _ _ (fun l gg D L m r Hl Hg HD => lin3e138_life1.v3_stack1 p N g l gg D L m r Hp HN Hl Hg HD) gg h X). Qed.
End Frz1V3.
End lin3e138_frz1.

Module lin3e235_price.
Import lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_lvk lin3e213_train lin3e20_zone lin3e214_end lin3e216_room lin3e221_loop
 lin3e223_place lin3e38_fin lin3e42_fast lin3e34_tr lin3e227_room lin3e230_fire lin3e233_train lin3e233_pass lin3e233_mark lin3e233_middle
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem returned_large q p I b B a :
 let z:=z3 q p in let f:=(3+z)%nat in
 scales3 q p -> middle q I -> Z.of_nat b<=Z.of_nat B+p4 p ->
 Z.of_N a=5+Z.of_nat B+(-32*train3 p I-48+128*p4 z-Z.of_nat b)+
    lin3e190_merge.bias [] f tE ->
 p4 f<=4*Z.of_N (a-2).
Proof.
 intros z f H M D E.
 pose proof (proj2 (proj2 (train3_range _ _ _ H M))) as R. fold z in R.
 pose proof (proj2 (end3_price _ _ H)) as K. fold z in K.
 assert (F:5<=Z.of_nat z) by (unfold z,z3;destruct H;lia).
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 assert (Y:p4 f=64*p4 z).
 { change (p4 (S (S (S z)))=64*p4 z). rewrite !fourS. lia. }
 assert (G:lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8).
 { unfold lin3e190_merge.bias,normal. cbn [baseF tlen tc length]. lia. }
 rewrite G in E. assert (A:Z.of_nat f=3+Z.of_nat z) by (unfold f;lia).
 lia.
Qed.
Theorem enough_B0 n a :
 let ka:=level n in let P:=upperP ka in
 p4 (3+z3 (third ka) (span3 n))<=4*Z.of_N (a-2) ->
 B0of P (M2K ka)<=Z.of_N (a-2).
Proof.
 intros ka P H. assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 apply large_B0.
 - exact (regA_PL ka 1 K).
 - pose proof (lvk2_K _ K) as F. fold (upperP ka) in F. fold P in F.
   destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & B & _). lia.
 - pose proof (compare_p4 (S (S (S (S (S (S (S (P+P))))))))
     (3+z3 (third ka) (span3 n)) ltac:(unfold z3,third,Pnx;fold P;lia)) as A.
   rewrite !fourS,p4plus in A. lia.
Qed.
End lin3e235_price.

Module lin3e394_odd.
Import lin3e203_ret lin3e359_return lin3e233_middle lin3e233_word lin3e233_mark lin3e233_train lin3e366_train lin3e246_phase lin3r_rules lin3t_round
 lin3b1_jump lin3c3_marker lin3e107_cfold lin3e190_merge lin3e194_cut lin3e394_cross lin3e38_lvk lin3e93_sweep.
Lemma enough_cross q e b :
 scales3 q (e-2) -> (power e<=Z.of_nat b)%Z -> chargeD q (e-2)<=b.
Proof.
 intros [H J] B. unfold chargeD,z3. unfold power in B.
 pose proof (lin3e38_lvk.p4_lin (e+2) ltac:(lia)). replace (Z.of_nat (e+3)) with (Z.succ (Z.of_nat (e+2))) in B by lia. rewrite Z.pow_succ_r in B by lia. lia.
Qed.
Definition after_db q e b r dst l s m G :=
 let I:=atOdd q s G in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 exists W, Rep (firstOdd q I) W (N.of_nat h) /\
 lin3e233_middle.middle q I /\
 before_drop q (e-2) I (B-(cellsFN F j+h)+cl K1 [0] W+h) l b r dst.
Theorem odd_cross q e b r c l s m G :
 scales3 q (e-2) -> (power e<=Z.of_nat b)%Z ->
 stoppedOdd q (mk6 *> trainE e b r) c l s m G ->
 exists dst, c -[tm]->* dst /\ after_db q e b r dst l s m G.
Proof.
 intros S0a Paid (H & M & ->).
 destruct (odd_word q _ _ _ _ ltac:(destruct S0a;lia) H M) as (W & RepW & Eq).
 pose proof (cross_only q (e-2) _ _ _ b S0a M RepW (enough_cross q e b S0a Paid)) as Path.
 unfold trainE. replace (e-1) with (S (e-2)) by (destruct S0a;lia).
 rewrite Eq.
 match goal with |- context [cfgS _ _ ?left ?j _] =>
   destruct (Path left j r) as (dst & Run & D) end.
 rewrite Nat2N.id in Run,D. exists dst. split;[exact Run|].
 exists W. exact (conj RepW (conj M D)).
Qed.
End lin3e394_odd.

Module lin3e401_first.
Import lin3e82_word lin3e116_abs lin3e213_train lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition priceV p := 2*p4 (S p)-2.
Definition branchK I := if Nat.eqb (bres I) 1 then K1 else KE.
Definition branchH I := if Nat.eqb (bres I) 1 then [] else [0%nat].
Definition firstV q p I :=
 let H:=priceV (S p) in
 match bres I with
 | O => 4*I+4-H
 | 1%nat => (-I+3+p4 (S q))/2-H
 | 2%nat => I-14-H
 | _ => I-17-H
 end.
Definition pairV q p I :=
 let J:=firstV q p I in
 (if Nat.eqb (bres I) 0 then J-14 else 4*J+4)-priceV p.
Definition enoughV q p I :=
 4*(mqZ (Z.of_nat q)+1)+64*Z.of_nat q+100<=p4 p /\
 8*p4 (S (S p))<=I /\ I+8*p4 (S (S p))<=p4 (S q).
Definition oneV q p I : sst :=
 match bres I with
 | O => (KV,[0%nat],S q,firstV q p I)
 | 1%nat => (K1,[],q,firstV q p I)
 | _ => (KE,[0%nat],q,firstV q p I)
 end.
Definition twoV q p I : sst := (branchK I,branchH I,S q,pairV q p I).
Lemma first_marker q p I : enoughV q p I ->
 vmk (KV,[0%nat],q,I) (6*lin3e0_fastphi.LpF (S p))%N=Some (oneV q p I).
Proof.
 intros (Budget & Low & High).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 unfold vmk,oneV,firstV,priceV. cbv zeta. unfold lval. cbn [hv]. rewrite sixLz,<-p4_eq.
 rewrite !fourS in *.
 destruct (bres I) as [|[|[|b]]];cbv zeta;
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity.
Qed.
End lin3e401_first.

Module lin3e401_scale.
Import lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e214_end lin3e213_train lin3e401_first lin3e216_room lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition far_scale z p :=
 10<=p /\ z<=3*p /\ p+6<=z.
Theorem enough_train q e I b p :
 let x:=e-2 in let z:=sizeD q x in
 scales3 q x -> lin3e233_middle.middle q I ->
 far_scale z p -> (Z.of_nat b<=p4 (z3 q x))%Z ->
 enoughV z p (valueD x I-Z.of_nat b).
Proof.
 intros x z Scale M (P & U & L) B.
 pose proof (train3_range _ _ _ Scale M) as (_ & Low & High).
 pose proof (scale_square p P) as Price.
 assert (Y:p4 (S z)=(256*p4 (z3 q x))%Z).
 { unfold z,sizeD. change (p4 (S (S (S (S (z3 q x)))))=(256*p4 (z3 q x))%Z).
   rewrite !fourS. ring. }
 assert (W:S (S (S p))<=z3 q x) by (unfold z,sizeD in L;lia).
 pose proof (compare_p4 _ _ W) as D. rewrite !fourS in D.
 unfold enoughV. split.
 - unfold mqZ. clear - P Price U x z;nia.
 - rewrite Y. unfold valueD. rewrite !fourS. clear - B D High Low P Price U x z;nia.
Qed.
End lin3e401_scale.

Module lin3e401_second.
Import lin3e82_word lin3e116_abs lin3e213_train lin3e93_sweep lin3e401_first.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma first_bounds q p I : enoughV q p I ->
 let J:=firstV q p I in
 4*p4 (S p)<=J /\
 match bres I with 1%nat => Nat.even (bres J)=true | _ => bres J=2%nat end.
Proof.
 intros (Budget & Low & High) J.
 destruct (bres_spec I) as (x & E & R).
 destruct (bres_spec J) as (y & F & S0a).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 unfold J,firstV,priceV in *. rewrite !fourS in *.
 destruct (bres I) as [|[|[|[|b]]]];try lia.
 all: match goal with |- context [bres ?z] => destruct (bres z) as [|[|[|[|c]]]] end;
  cbn [Nat.even] in *;split;try reflexivity;(clear - Budget E F High N R S0a;lia).
Qed.
Lemma next_marker q p I : enoughV q p I ->
 vmk (oneV q p I) (6*lin3e0_fastphi.LpF p)%N=Some (twoV q p I).
Proof.
 intro E. pose proof (first_bounds _ _ _ E) as (A & R).
 destruct E as (B & _).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 unfold oneV,twoV,branchK,branchH,pairV,priceV. cbv zeta.
 destruct (bres I) as [|[|[|b]]];cbn [Nat.eqb].
 all: unfold vmk;cbv zeta;rewrite sixLz,<-p4_eq;unfold lval;cbn [hv].
 all: try rewrite R.
 all: rewrite fourS in A;rewrite !fourS.
 all: try (repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity).
 destruct (bres_spec (firstV q p I)) as (_ & _ & T).
 destruct (bres (firstV q p I)) as [|[|[|[|c]]]];try discriminate;try lia;
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity.
Qed.
End lin3e401_second.

Module lin3e401_through.
Import lin3e82_word lin3e116_abs lin3e17_val lin3e213_train lin3e93_sweep lin3e401_first lin3e401_second.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma after_pair q p I : enoughV q p I ->
 bres (pairV q p I)=2%nat /\ p4 p<=pairV q p I.
Proof.
 intro E. pose proof (first_bounds _ _ _ E) as (A & R).
 destruct E as (B & _).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 destruct (bres_spec (firstV q p I)) as (u & U & _).
 destruct (bres_spec (pairV q p I)) as (v & V & L).
 unfold pairV,priceV in *. rewrite !fourS in *.
 destruct (bres I) as [|[|[|b]]];cbn [Nat.eqb] in *;lia.
Qed.
Definition outV q p I : sst :=
 (branchK I,branchH I,(p+S q)%nat,trv p (pairV q p I)).
Theorem through_far q p I : enoughV q p I ->
 vtrain (KV,[0%nat],q,I) (dtsN (S (S p)))=Some (outV q p I).
Proof.
 intro E. destruct (after_pair _ _ _ E) as (R & A).
 rewrite !dtsN_S. cbn [vtrain]. rewrite (first_marker _ _ _ E),(next_marker _ _ _ E).
 unfold twoV,outV. destruct p as [|p];[reflexivity|].
 assert (K:branchK I=K1 \/ branchK I=KE).
 { unfold branchK. destruct (Nat.eqb (bres I) 1);auto. }
 rewrite (vtrain_dts _ K _ _ _ _ R).
 rewrite thr_suff;[reflexivity|]. rewrite <-p4_eq. unfold lval,branchH.
 pose proof (four_pos (S p)). destruct (Nat.eqb (bres I) 1);cbn [hv];lia.
Qed.
End lin3e401_through.

Module lin3e402_band.
Import lin3e116_abs lin3e214_end lin3e213_train lin3e401_first lin3e401_through lin3e401_scale lin3e126_foldz lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition weightV I := if Nat.eqb (bres I) 1 then 2 else 4.
Lemma pair_band q p I : enoughV q p I ->
 p4 p<=pairV q p I /\ pairV q p I+8*p4 p<=weightV I*p4 (S q).
Proof.
 intro E. split;[exact (proj2 (after_pair _ _ _ E))|].
 destruct E as (B & L & U).
 pose proof (four_pos p).
 unfold pairV,weightV,firstV,priceV. cbv zeta. rewrite !fourS in *.
 destruct (bres I) as [|[|[|d]]];cbn [Nat.eqb];lia.
Qed.
Lemma train_band q p I : (10<=p)%nat -> enoughV q p I ->
 let y:=(p+S q)%nat in let t:=trv p (pairV q p I) in
 4*p4 p<=t /\ t+4*p4 p<=weightV I*p4 y.
Proof.
 intros P E y t. destruct (pair_band _ _ _ E) as (L & U).
 pose proof (trv_formula p (pairV q p I)) as T. fold t in T.
 pose proof (four_pos p).
 pose proof (scale_square p P).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) L).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) U).
 unfold y. rewrite p4plus.
 replace (weightV I*(p4 p*p4 (S q))) with (p4 p*(weightV I*p4 (S q))) by ring.
 clear - H H0 H1 H2 L P T U t;nia.
Qed.
Lemma clearance q p : far_scale q p ->
 let y:=Z.of_nat (p+S q) in
 4*(mdeZ y+1)+32*y+80<=2*p4 p /\
 4*(mdvZ y+1)+32*y+80<=2*p4 p.
Proof.
 intros (P & U & L) y.
 pose proof (scale_square p P).
 assert (Y:y<=4*Z.of_nat p+1) by (unfold y;lia).
 assert (Y0:0<=y) by (unfold y;lia).
 unfold mdeZ,mdvZ. split;nia.
Qed.
End lin3e402_band.

Module lin3e402_end.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e107_cfold lin3e126_foldz lin3e126_dv lin3e136_fs lin3e402_gate
 lin3e51_wakef lin3e12_place lin3d27_death lin3c3_marker lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition died y l X :=
 ls l [2;X] {{C}}> [S1] *> [S0]^^(6*Lp y+2) *>
   trainR (dtr y) (mk6 *> [S0]^^6 *> Ddeath *> 0inf).
Definition frozen y l X :=
 lin3w_wipe.CHr l [] (repeat Tp X) (fzB (S y) (tc tE *> 0inf)).
Lemma end_one y t g W G l n :
 let s:sst:=(K1,[],y,t) in
 vendV s g=Some (K1,[0%nat],S y,(oneEnd y t-Z.of_N g)%Z) ->
 (12*Z.of_nat (S y)<=oneEnd y t-Z.of_N g)%Z -> 1<=y ->
 Rep s W G ->
 exists X, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ died y l X /\
 (Z.of_nat X=Z.of_nat (n+clS s W+N.to_nat G+10)+oneEnd y t+p4 (S (S y))-4*Z.of_nat (S y)-4)%Z.
Proof.
 intros s F H A R.
 pose proof (vobjZC_ok s (ZV [] g) _ F) as Step.
 destruct (death_1_blank _ _ _ (S y) _ ltac:(lia) 0 Step ltac:(rewrite Nat2Z.inj_0,Z.mul_0_l,Z.add_0_r;exact H) W G R l n)
   as (X & Run & Price).
 cbn [objZ map trainR] in Run. rewrite zinf in Run. replace (S y-1) with y in Run by lia.
 exists X. split;[exact Run|]. cbn [olenZ1 tlenN] in Price. lia.
Qed.
Lemma end_even y t g W G l n :
 let s:sst:=(KE,[0%nat],y,t) in
 vendV s g=Some (KE,[],S (S y),(evenEnd y t-Z.of_N g)%Z) ->
 (12*Z.of_nat (S (S y))<=evenEnd y t-Z.of_N g)%Z ->
 Rep s W G ->
 exists X, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ frozen y l X /\
 (Z.of_nat X=Z.of_nat (n+clS s W+N.to_nat G+10)+evenEnd y t-4*Z.of_nat (S (S y))-4-Z.of_nat (tlen tE))%Z.
Proof.
 intros s F H R.
 pose proof (vobjZC_ok s (ZV [] g) _ F) as Step.
 destruct (freeze_P_blank _ _ _ (S (S y)) _ ltac:(lia) KE ltac:(discriminate) Step H W G R l [] n)
   as (X & Run & Price).
 cbn [objZ map trainR] in Run. rewrite zinf in Run. replace (S (S y)-1) with (S y) in Run by lia.
 exists X. split;[exact Run|]. cbn [olenZ1 tlenN kT] in Price. lia.
Qed.
End lin3e402_end.

Module lin3e402_finish.
Import lin3r_rules lin3t_round lin3b1_jump lin3e107_cfold lin3e116_abs lin3e213_train lin3e401_first lin3e401_through lin3e401_scale lin3e126_dv
 lin3e402_end lin3e402_gate lin3e402_band lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition outcome (one:bool) y t l B dst :=
 exists X, if one then
   dst=died y l X /\
   (Z.of_nat X=Z.of_nat (B+10)+oneEnd y t+p4 (S (S y))-4*Z.of_nat (S y)-4)%Z
 else
   dst=frozen y l X /\
   (Z.of_nat X=Z.of_nat (B+10)+evenEnd y t-4*Z.of_nat (S (S y))-4-Z.of_nat (tlen tE))%Z.
Theorem finish_far_train q p I W G l n :
 let y:=p+S q in let t:=trv p (pairV q p I) in let s:=outV q p I in
 far_scale q p -> enoughV q p I -> Rep s W G ->
 exists dst, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ dst /\
 outcome (Nat.eqb (bres I) 1) y t l (n+clS s W+N.to_nat G) dst.
Proof.
 intros y t s Scale E R.
 pose proof (train_band _ _ _ (proj1 Scale) E) as (Low & High).
 pose proof (clearance _ _ Scale) as (AE & A1).
 fold y t in Low,High,AE,A1.
 assert (M:bres t=2).
 { unfold t. destruct p as [|p];[destruct Scale;lia|apply bres_trv]. }
 set (g:=Z.to_N (2*p4 p)).
 assert (Eq:Z.of_N g=(2*p4 p)%Z) by (unfold g;pose proof (four_pos p);lia).
 unfold s,outV,branchK,branchH in R |- *. unfold weightV in High. fold y t in R |- *.
 destruct (Nat.eqb (bres I) 1).
 - destruct (one_gate y t g ltac:(lia) ltac:(lia) M ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_one y t g W G l n Test Bound ltac:(lia) R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
 - destruct (even_gate y t g ltac:(lia) ltac:(lia) M ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_even y t g W G l n Test Bound R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
Qed.
End lin3e402_finish.

Module lin3e403_walk.
Import lin3r_rules lin3e107_cfold lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e394_cross lin3e116_abs lin3e213_train
 lin3e401_first lin3e401_through lin3e401_scale lin3e126_dv lin3e96_ind lin3e401_far lin3e402_finish lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paid_out q e p I b j l dst :=
 let x:=e-2 in let z:=sizeD q x in
 let J:=(valueD x I-Z.of_nat b)%Z in
 outcome (Nat.eqb (b mod 4) 1) (p+S z) (trv p (pairV z p J)) l
  (j+trainMass (S (S x))+14+b+trainMass (S (S p))) dst.
Theorem costed q e p I b j l src :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j l b (farS (FarO (S (S p)))) src ->
 exists dst, src -[tm]->+ dst /\ paid_out q e p I b j l dst.
Proof.
 intros Scale Size Top Mid (W & n & g & RepW & Eq & Room & Cost & Bal).
 set (x:=e-2) in *. set (z:=sizeD q x) in *.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. fold x z in E.
 destruct (vtrainC_ok _ _ _ (through_far z p _ E) W _ RepW l n (Dv *> 0inf))
   as (Y & h & v & RepY & Run & Count).
 rewrite Nat2N.id,dts_dtsN in Run. rewrite Nat2N.id in Count.
 destruct (finish_far_train _ _ _ Y h l v Size E RepY) as (dst & Move & Out).
 exists dst. split.
 - rewrite Eq,far_odd_train by lia. exact (evstep_progress_trans _ _ _ _ Run Move).
 - assert (H:bres (valueD x I-Z.of_nat b)=b mod 4).
   { unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)).
     pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). lia. }
   rewrite Count,H in Out. unfold paid_out. fold x z.
   replace (j+trainMass (S (S x))+14+b) with (n+cl KV [0] W+g) by lia.
   exact Out.
Qed.
End lin3e403_walk.

Module lin3e403_word.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e82_word lin3e17_any lin3e15_psi lin3r19_jump lin3r20_jumpc lin3e190_merge lin3e136_gap
 lin3e38_lvk lin3e213_train lin3e9_unit lin3e16_turn lin3e233_middle lin3e232_odd lin3e196_contact lin3e122_dig lin3e65_child lin3e233_word
 lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem odd_word_size q j h s G : (5<=q)%nat ->
 oddHit q j h (shortOdd q s G) -> middle q (atOdd q s G) ->
 exists W, Rep (firstOdd q (atOdd q s G)) W (N.of_nat h) /\
 cellsFN (FO q t1) j=cl K1 [0%nat] W /\
 forall l m r, scene (FO q t1) j l m h r =
 cfgS (firstOdd q (atOdd q s G)) W l m ([S0]^^h *> r).
Proof.
 intros Q (_ & (_ & J) & _ & _ & D) (L & _).
 pose proof (used_psi (FO q t1) j j (or_intror eq_refl) J (N.le_refl _)) as E.
 rewrite N.sub_diag,!psi_t1 in E. unfold shortOdd in D.
 assert (P:psi (FO q tE) j-Z.of_nat h=psi (FO q tE) s-Z.of_N G) by lia.
 pose proof (lin3e38_lvk.p4_lin q Q) as V. rewrite <-p4_eq in V.
 unfold atOdd in L. rewrite fourS in L.
 assert (H:(N.to_nat j<=2*Lp q)%nat).
 { change (j<=2*LpN q)%N in J. rewrite LpN_eq in J. lia. }
 destruct (upper_region q _ H ltac:(rewrite UO_psi by exact H;rewrite N2Nat.id,<-p4_eq,fourS;lia))
   as (W & R & T & X & A).
 apply (f_equal N.of_nat) in A. rewrite !N2Nat.id in A.
 destruct (identify [0%nat] q t1 W eq_refl R T X (or_intror eq_refl)) as (_ & _ & C & M).
 change (phiFN (FO q t1) (stOf q true (idx W))=((2%nat::[0%nat])++dg W++[0%nat],t1)) in C.
 rewrite A in C.
 change (psi (FO q t1) (stOf q true (idx W))=Ew W+lin3e190_merge.bias [0%nat] q t1) in M.
 rewrite A,psi_t1 in M. unfold lin3e190_merge.bias in M.
 change (psi (FO q tE) j-1=Ew W+lin3r20_jumpc.Kc (FO q t1) (regN true)) in M.
 rewrite Kc_hb,<-p4_eq in M.
 exists W. split.
 - split;[intro Z0;rewrite Z0 in T;cbn in T;lia|]. split;[exact T|]. split;[reflexivity|].
   unfold Eh,atOdd. change (hv [0%nat]) with 0. lia.
 - split;[unfold cellsFN;rewrite C;reflexivity|]. intros l m r. unfold scene. rewrite C. unfold cfgS,firstOdd. rewrite cfgK_P by discriminate. reflexivity.
Qed.
End lin3e403_word.

Module lin3e403_odd.
Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3c3_marker lin3e190_merge lin3e194_cut lin3e233_mark lin3e233_train lin3e233_middle
 lin3e366_train lin3e394_cross lin3e394_odd lin3e401_scale lin3e96_ind lin3e403_word lin3e246_phase lin3e359_return lin3e203_ret lin3e403_walk
 lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stop_room F s g n :
 famOK F -> (s<=maxSN F)%N ->
 let U:=offset F s g in
 cellsFN F (stopAt F U)+remGap F U<=mass F s n g.
Proof.
 intros K S0a U.
 assert (A:(U<=psi F s)%Z) by (unfold U,offset;lia).
 pose proof (stop_spec F U (Z.le_trans _ _ _ A (increasing _ _ _ K (N.le_refl _) S0a))) as Cut.
 pose proof (cutoff_le _ _ _ _ s K Cut A) as J.
 destruct Cut as (_ & E & _). unfold U in E,J |- *. unfold offset,psi in E,J |- *. unfold mass. lia.
Qed.
End lin3e403_odd.

Module lin3e422_cap.
Import lin3k_phi lin3e38_lvk lin3e216_room lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e116_abs lin3e214_end lin3e213_train
 lin3e401_first lin3e401_scale lin3e126_foldz lin3e402_end lin3e402_gate lin3e402_band lin3e402_finish lin3e403_walk lin3e242_fall lin3e197_span
 lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma train_bounds q p I l B dst :
 far_scale q p -> enoughV q p I -> bres I=1 -> (Z.of_nat (B+10)<=p4 (p+S q))%Z ->
 outcome true (p+S q) (trv p (pairV q p I)) l B dst ->
 exists X, dst=died (p+S q) l X /\
 (p4 (S (S (p+S q)))<=Z.of_nat X-2 /\ Z.of_nat X<=16*p4 (S (p+S q)))%Z.
Proof.
 intros Scale E M Cap (X & Eq & Pay). exists X. split;[exact Eq|].
 pose proof (train_band _ _ _ (proj1 Scale) E) as (Low & High).
 pose proof (clearance _ _ Scale) as (_ & A1).
 unfold weightV in High. rewrite M in High. cbn [Nat.eqb] in High.
 set (y:=p+S q) in *. set (t:=trv p (pairV q p I)) in *.
 pose proof (four_pos p).
 assert (C: (0<=mdvZ (Z.of_nat y))%Z) by (unfold mdvZ;nia).
 unfold oneEnd in Pay. rewrite !fourS in Pay |- *. lia.
Qed.
End lin3e422_cap.

Module lin3e426_down.
Import lin3e82_word lin3e190_merge lin3e213_contact lin3e38_lvk lin3e213_train lin3m2_ahalf lin3e233_train lin3e233_end lin3e233_mark lin3e233_middle
 lin3e247_paid lin3e366_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition final_val q p I b :=
 (-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma room_after q p I b W Z v :
 let f:=sizeD q p in let V:=final_val q p I b in let g:=N.to_nat Z+(b-paid4 p) in
 scales3 q p -> middle q I -> (16*p4 f<=Z.of_nat b)%Z ->
 Rep (after3 q p I (paid4 p)) W Z ->
 data KE [] f V (full KE [] W v g) W v g /\
 (8*p4 f<=base f-V-Z.of_nat (cOv f))%Z.
Proof.
 intros f V g A M H (X & L & _ & E).
 destruct (train3_range q p I A M) as (_ & B & J).
 destruct (end3_price q p A) as (_ & D).
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paid4 p)+Z.of_N Z)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=S (S (S z))) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 pose proof (paid4_eq p) as U.
 assert (R:(p4 f=64*p4 z)%Z) by (rewrite F,!fourS;lia).
 pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 unfold final_val in V. fold z in V.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
Definition bare f (l:side) a := l {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv f *> 0inf.
End lin3e426_down.

Module lin3e426_train.
Import lin3e17_val lin3e233_pass lin3e51_sweepv lin3e197_span lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3c3_marker lin3e116_abs.
Lemma tail_blank p b : mk6 *> lin3e197_span.behind (S (S p)) 0 0inf=objsV [lastObj p b] 0inf.
Proof.
 unfold lin3e197_span.behind,lastObj.
 replace (S (S p)-1) with (S p) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S p)). cbn [map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S p)))) with (6*Lp (S p)) by lia.
 rewrite !zeros_inf. reflexivity.
Qed.
End lin3e426_train.

Module lin3e428_price.
Import lin3r_rules lin3t_round lin3b1_jump lin3b2_rle lin3r20_round lin3e107_cfold lin3e190_merge lin3e38_lvk lin3e216_room lin3e233_train
 lin3e234_fall lin3e233_pass lin3e233_end lin3e233_mark lin3e233_middle lin3e247_paid lin3e366_train lin3e235_price lin3e426_down lin3e213_train
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma last_charge q p I B a :
 let z:=z3 q p in let f:=sizeD q p in
 scales3 q p -> middle q I ->
 (Z.of_nat B<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z ->
 (Z.of_N a=5+Z.of_nat B+final_val q p I (paid4 p)+lin3e190_merge.bias [] f tE)%Z ->
 (Z.of_N a<=4*p4 f)%Z.
Proof.
 intros z f Scale Mid Bound Eq.
 destruct (train3_range _ _ _ Scale Mid) as (_ & Low & High).
 assert (Q:5<=q /\ S (S p)<=q /\ q<=z) by (unfold z,z3;destruct Scale;lia).
 pose proof (compare_p4 q z ltac:(lia)).
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as Hlin. rewrite <-p4_eq in Hlin.
 pose proof (mass_formula (S (S p))).
 change (Z.of_nat B<=8*p4 q+Z.of_nat (trainMass (S (S p))+(15+N.to_nat (N.of_nat (paid4 p)))))%Z in Bound.
 assert (A:(p4 f=64*p4 z)%Z) by (change (p4 (S (S (S z)))=64*p4 z)%Z;rewrite !fourS;lia).
 assert (G:(lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8)%Z).
 { unfold lin3e190_merge.bias,normal. cbn [baseF tlen tc length]. lia. }
 unfold final_val in Eq. fold z in Low,High,Eq. rewrite G in Eq. lia.
Qed.
Theorem bounded_after q p I W Z v l :
 let f:=sizeD q p in
 scales3 q p -> middle q I -> Rep (after3 q p I (paid4 p)) W Z ->
 (Z.of_nat (full KE [] W v (N.to_nat Z))<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z ->
 exists a, (2<=a)%N /\ (p4 f<=4*Z.of_N (a-2))%Z /\
 (Z.of_N a<=4*p4 f)%Z /\
 cfgS (after3 q p I (paid4 p)) W l v ([S0]^^(N.to_nat Z) *> 0inf)
 -[tm]->+ bare f l a.
Proof.
 intros f A M R Bound.
 set (b:=Z.to_nat (16*p4 f)).
 assert (H:(16*p4 f<=Z.of_nat b)%Z) by (unfold b;pose proof (four_pos f);lia).
 set (V:=final_val q p I b). set (g:=N.to_nat Z+(b-paid4 p)).
 set (B:=full KE [] W v g).
 destruct (room_after q p I b W Z v A M H R) as (D & J). fold f V g B in D,J.
 destruct (discard KE [] f V B W v g l 0inf ltac:(discriminate) D)
  as (s & m & h & _ & K & Y & U & Run).
 pose proof (four_pos f).
 destruct (even_fall f s m h V B K Y U ltac:(lia)) as (X & L & T).
 eexists. split;[exact L|]. split.
 - refine (returned_large q p I b B _ A M _ X).
   pose proof (paid4_eq p). unfold B,full,g. lia.
 - split.
   { refine (last_charge q p I _ _ A M Bound _). unfold B,full,g,V,final_val in X.
     unfold full,final_val. pose proof (paid4_eq p). assert (p4 p<=p4 f)%Z by (apply compare_p4;unfold f,sizeD,z3;lia).
     fold f b in X |- *. lia. }
   specialize (T l [] 0inf). unfold overflow3 in T. rewrite zeros_inf in T.
   unfold packet in Run. rewrite zeros_inf in Run |- *.
   exact (evstep_progress_trans _ _ _ _ Run T).
Qed.
End lin3e428_price.

Module lin3e428_train.
Import lin3e233_mark lin3e233_end lin3e233_pass lin3e233_middle lin3e233_word lin3e197_span lin3r_rules lin3t_round lin3b1_jump lin3c3_marker
 lin3e107_cfold lin3e190_merge lin3e426_down lin3e247_paid lin3e366_train lin3e246_phase lin3e426_train lin3e428_price lin3e403_word lin3e403_odd
 lin3e93_sweep.
Theorem bounded_train q h c l s m G :
 scales3 q (h-2) ->
 (s<=2*LpN q)%N ->
 (Z.of_nat (mass (FO q t1) s (N.to_nat m) (N.to_nat G))<=8*p4 q)%Z ->
 stoppedOdd q (mk6 *> lin3e197_span.behind h 0 0inf) c l s m G ->
 exists a, (2<=a)%N /\ (p4 (sizeD q (h-2))<=4*Z.of_N (a-2))%Z /\
 (Z.of_N a<=4*p4 (sizeD q (h-2)))%Z /\ c -[tm]->+ bare (sizeD q (h-2)) l a.
Proof.
 intros A L0 Bound (Hit & M & ->). set (p:=h-2) in *.
 set (I:=atOdd q s G) in *.
 destruct (odd_word_size q _ _ s G ltac:(destruct A;lia) Hit M) as (X & R & Width & C).
 assert (B:(p4 p<=Z.of_nat (paid4 p))%Z) by (rewrite paid4_eq;lia).
 rewrite C. replace h with (S (S p)) by (unfold p in *;destruct A;lia).
 rewrite (tail_blank p (paid4 p)).
 match goal with |- context [cfgS _ _ _ ?j _] =>
   destruct (vobjXC_ok _ _ _ (end3 q p I (paid4 p) A M B) X _ R l j 0inf)
     as (W & Z & u & Y & Run & T) end.
 rewrite Nat2N.id in Run,T.
 pose proof (stop_room (FO q t1) s (N.to_nat G) (N.to_nat m) (or_intror eq_refl) L0) as Room.
 cbn [clS firstOdd lin3e233_end.after3] in T. rewrite <-Width in T.
 match type of T with _ = ?j + _ =>
 replace j with (mass (FO q t1) s (N.to_nat m) (N.to_nat G)) in T by (clear - Room;lia) end.
 assert (Cost:(Z.of_nat (full KE [] W u (N.to_nat Z))<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z).
 { unfold full. rewrite T,Nat2Z.inj_add. apply Z.add_le_mono_r. exact Bound. }
 destruct (bounded_after q p I W Z u l A M Y Cost) as (a & L & Price & Max & Path).
 exists a. exact (conj L (conj Price (conj Max (evstep_progress_trans _ _ _ _ Run Path)))).
Qed.
End lin3e428_train.

Module lin3e605_wake.
Import List Arith Lia ZArith NArith Individual62 ES_v3 lin3r_rules lin3k_phi lin3e82_word lin3e107_cfold lin3e51_wakef lin3e98_frz0 lin3e131_frzv3
 lin3e138_frz1 lin3e138_frz1c lin3e138_life1 lin3e136_gap lin3e213_train lin3e214_end lin3e401_first lin3e401_scale lin3e93_sweep ListNotations.
Local Open Scope nat_scope.
Definition wakePrice q := 4*(mv3 (2*q) q+1)+12*q.
Definition wakeValue q I := ((-I+3*Z.of_nat (bres I)+4+4*p4 q)/2)%Z.
Definition wakeState q p I : sst :=
 (KE,[],q,(wakeValue q I-Z.of_nat (6*Lp p))%Z).
Local Opaque p4 Lp bres.
Lemma wake_space q p I :
 far_scale q p -> enoughV q p I ->
 1<=p /\ (24<=lval [0%nat] q I /\
 lval [0%nat] q I+2*Z.of_nat (wakePrice q)<=4*p4 q)%Z /\
 wakePrice q<=6*Lp p.
Proof.
 intros (P & U & L) (_ & X & Y).
 pose proof (lin3e214_end.scale_square p P) as D.
 pose proof (p4_Lp p) as A. rewrite fourS in A. rewrite (fourS (S p)),(fourS p) in X,Y. rewrite (fourS q) in Y.
 destruct (bres_spec I) as (d & R & B).
 unfold lval. change (hv [0]) with 0%Z. rewrite Z.mul_0_l.
 assert (Z.of_nat q*Z.of_nat q<=9*Z.of_nat p*Z.of_nat p)%Z by nia.
 assert (J:(Z.of_nat (wakePrice q)<=p4 p)%Z).
 { clear - D H U P. unfold wakePrice,mv3. repeat (rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul). lia. }
 pose proof (four_pos p). split;[lia|]. split.
 - split.
   + lia.
   + lia.
 - lia.
Qed.
Theorem counted_one q p I g :
 far_scale q p -> enoughV q p I -> 2<=bres I<=3 ->
 forall W G, Rep (KV,[0],q,I) W G -> forall l n r,
 exists W' G' n', Rep (wakeState q p I) W' G' /\
 cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S1] *> [S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (wakeState q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind1 p g r) /\
 n'+clS (wakeState q p I) W'+N.to_nat G'+length (fb1L p g)=
 n+clS (KV,[0],q,I) W+N.to_nat G+length (fz1L p (Nfz p+g)).
Proof.
 intros S0a V H W G R.
 destruct (wake_space _ _ _ S0a V) as (P & (A & B) & C).
 destruct (landingC KV [0] q I W G R ltac:(lia)) as (X & NE & L & E & D & Run).
 eapply (fin_stepC KV [0] I W G KE [] q (wakeValue q I) (6*Lp p) (wakePrice q)
    X (fun r=>fzB p ([S1] *> [S0]^^(Nfz p+g) *> r)) (fbehind1 p g)
    (fz1L p (Nfz p+g)) (fb1L p g) (fz1_L p _) (fb1_L p g) Run C).
 unfold wakePrice in B,C |- *. rewrite p4_eq in B.
 destruct (frozen1_V_g23_law_hd p P _ g (frz_room0 p) (bres I) 0 X H
   ltac:(lia) NE ltac:(lia) ltac:(rewrite L;lia) ltac:(rewrite L;lia))
   as (Y & k & c & _ & _ & M & F & Cost & Path).
 rewrite L in M,F,Cost.
 exists Y,k,c. split;[intro J;rewrite J in M;cbn [length] in M;destruct S0a;lia|].
 split;[exact M|]. split;[reflexivity|]. split;[|exact (conj Cost Path)].
 unfold wakeValue. rewrite p4_eq. lia.
Qed.
End lin3e605_wake.

Module lin3e605_rear.
Import Individual62 lin3r_rules lin3e605_wake lin3e401_scale lin3e401_first lin3e394_cross lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train
 lin3e107_cfold lin3e138_life1 lin3e138_frz1c lin3e98_frz0 lin3e51_wakef lin3e44_reach lin3e213_train lin3e93_sweep.
Lemma crossed_residue p I b :
 bres (valueD p I-Z.of_nat b)=b mod 4.
Proof.
 destruct (bres_spec (valueD p I-Z.of_nat b)) as (d & D & S0a).
 pose proof (Nat.div_mod b 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound b 4 ltac:(lia)).
 unfold valueD in *. lia.
Qed.
Definition one_done q e p b I j l dst :=
 let x:=e-2 in let z:=sizeD q x in
 exists W G n,
 let J:=(valueD x I-Z.of_nat b)%Z in let s:=wakeState z p J in
 lin3e233_middle.middle q I /\ enoughV z p J /\
 Rep s W G /\
 n+clS s W+N.to_nat G+length (fb1L p 0)=
 j+trainMass (S (S x))+14+b+length (fz1L p (Nfz p+0)) /\
 dst=cfgS s W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf).
Theorem take_one q e p b src left I j :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> 2<=b mod 4 ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j left b (fzB p ([S1] *> 0inf)) src ->
 exists dst, src -[tm]->* dst /\ one_done q e p b I j left dst.
Proof.
 intros Scale Size Top B Mid Before.
 destruct Before as (W & n & g & RepW & Eq & Room & Cost & Bal).
 set (x:=e-2) in *. set (z:=sizeD q x) in *.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. fold x z in E.
 assert (R:2<=bres (valueD x I-Z.of_nat b)<=3).
 { rewrite crossed_residue. pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). lia. }
 destruct (counted_one z p _ 0 Size E R W _ RepW left n 0inf)
   as (Y & h & v & RepY & Run & Count).
 rewrite Nat2N.id,lin3e44_reach.zeros_blank in Run.
 rewrite Nat2N.id in Count.
 eexists. split;[rewrite Eq;exact Run|].
 exists Y,h,v.
 split;[exact Mid|]. split;[exact E|]. split;[exact RepY|].
 split;[|reflexivity]. etransitivity;[exact Count|]. unfold trainMass. fold x. cbn [clS]. unfold trainMass in Bal. lia.
Qed.
End lin3e605_rear.

Module lin3e605_split.
Import Individual62 lin3r_rules lin3e605_rear lin3e403_walk lin3e233_mark lin3e233_middle lin3e394_cross lin3e401_scale lin3e476_step lin3e96_ind
 lin3e394_odd lin3e366_train lin3e233_train lin3e203_ret lin3e93_sweep.
Definition farSize (bare:bool) u := if bare then u-1 else u-2.
End lin3e605_split.

Module lin3e611_train.
Import Individual62 lin3e213_train lin3e401_scale lin3k_phi lin3e136_gap lin3e82_word lin3e17_val lin3e401_first lin3e605_wake lin3e116_abs
 lin3e51_sweepv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition residueValue q p I := wakeValue q I-Z.of_nat (6*Lp p).
Definition endValue q p I := 64*trv p (residueValue q p I)+80.
Definition endSize (q p:nat) := (3+(p+q))%nat.
Local Opaque bres p4 Lp.
Lemma start_bound q p I : enoughV q p I ->
 56*p4 p<=residueValue q p I /\ (bres (residueValue q p I)<3)%nat.
Proof.
 intros (_ & _ & A). destruct (bres_spec I) as (a & E & B).
 destruct (bres_spec (residueValue q p I)) as (c & C & D).
 pose proof (p4_Lp p) as P. rewrite (fourS (S p)),(fourS p),(fourS q) in A. rewrite fourS in P.
 assert (W:wakeValue q I=2*(a+Z.of_nat (bres I)+1+p4 q)).
 { unfold wakeValue. lia. }
 split.
 - unfold residueValue. rewrite W. lia.
 - remember (bres (residueValue q p I)) as r. unfold residueValue in C. rewrite W in C. lia.
Qed.
Lemma after_wake q p I : far_scale q p -> enoughV q p I ->
 vobj (wakeState q p I) (OA (dtsN p) 0)=Some (KV,[],endSize q p,endValue q p I).
Proof.
 intros (P & _ & _) E. destruct p as [|[|p]];try lia.
 destruct (start_bound _ _ _ E) as [A B].
 set (J:=residueValue q (S (S p)) I) in *.
 assert (L:0<=lval [] q J).
 { unfold lval. cbn [hv]. pose proof (four_pos (S (S p))). lia. }
 assert (H:8*4^Z.of_nat (S p)<=15*lval [] (S q) (I1of J p)).
 { unfold lval. cbn [hv]. unfold I1of. rewrite <-!p4_eq.
   rewrite fourS in A. rewrite (fourS (S p)). pose proof (four_pos (S p)). lia. }
 pose proof (absorb_KE [] q J p true 0%N B L H) as F.
 change (vobj (KE,[],q,J) (OA (dtsN (S (S p))) 0)=
    Some (KV,[],(3+(S p+S q))%nat,64*trv (S p) (I1of J p)+80-Z.of_N 0)) in F.
 change (Z.of_N 0) with 0 in F. rewrite Z.sub_0_r in F. unfold endSize. replace (S (S p)+q)%nat with (S p+S q)%nat by lia.
 unfold endValue. fold J.
 replace (trv (S (S p)) J) with (trv (S p) (I1of J p)).
 - exact F.
 - change (trv (S p) (I1of J p)=trv (S p) (4*J+6-2*4^Z.of_nat (S (S p)))).
   f_equal. unfold I1of. ring.
Qed.
End lin3e611_train.

Module lin3e610_bound.
Import Individual62 lin3e213_train lin3e233_mark lin3e233_middle lin3e233_train lin3e366_train lin3e402_end lin3b1_jump lin3t_round lin3e401_first
 lin3e402_gate lin3e402_finish lin3e116_abs lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 bres.
Lemma cross_top q x I b : scales3 q x -> lin3e233_middle.middle q I ->
 4*(valueD x I-Z.of_nat b)<=3*p4 (S (sizeD q x))+608.
Proof.
 intros A B. pose proof (train3_range _ _ _ A B) as (_ & _ & H).
 unfold valueD,sizeD. change (3+z3 q x)%nat with (S (S (S (z3 q x)))).
 rewrite !fourS. lia.
Qed.
Lemma pair_top z p J :
 (10<=p)%nat -> 4*J<=3*p4 (S z)+608 -> bres J<>1%nat ->
 pairV z p J+2<=3*p4 (S z).
Proof.
 intros P C M. pose proof (scale_square p P).
 assert (L:1000<=p4 p) by nia.
 unfold pairV,firstV,priceV. cbv zeta. rewrite !fourS in *.
 destruct (bres J) as [|[|[|r]]];cbn [Nat.eqb];lia.
Qed.
Lemma tail_top z p J :
 (10<=p)%nat -> 4*J<=3*p4 (S z)+608 -> bres J<>1%nat ->
 trv p (pairV z p J)<=3*p4 (p+S z).
Proof.
 intros P C M. pose proof (pair_top _ _ _ P C M) as H.
 pose proof (trv_formula p (pairV z p J)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) (Z.lt_le_incl _ _ (four_pos p)) H).
 rewrite p4plus. nia.
Qed.
End lin3e610_bound.

Module lin3e611_tail.
Import Individual62 lin3w_wipe lin3r_round lin3e52_even.
Definition behindV y l v := lin3w_wipe.CHr l [] (repeat Tp (S v)) (lin3e52_even.fzV y 0inf).
End lin3e611_tail.

Module lin3e613_leaf.
Import Individual62 lin3r_rules lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e605_rear lin3e605_split lin3e476_step lin3e472_return
 lin3e611_train lin3e611_tail lin3e610_bound lin3e93_sweep.
Definition paySize u rho := if Nat.eqb rho 1 then u-2 else u-1.
End lin3e613_leaf.

Module lin3e609_zero.
Import Individual62 lin3r_rules lin3b1_jump lin3c1_entry lin3e136_gap lin3e15_psi lin3e17_any lin3k_phi lin3s7_blk lin3t_round lin3e82_word
 lin3e107_cfold lin3e51_wakef lin3e138_frz1c lin3e133_frzb lin3e93_sweep.
Definition rearBlock (P : nat) : list ps := blk P (Lp P - 2).
Lemma rearBlock_facts P : 1 <= P -> okG (rearBlock P) /\ length (rearBlock P) = P /\ rearBlock P <> [] /\
  (Ew (rearBlock P) + Z.of_N (cellsW (rearBlock P)) = p4 (S P) - 2 * Z.of_nat P - 7)%Z.
Proof.
  intro Hp. pose proof (Lp_ge5 P Hp) as H5. unfold rearBlock.
  assert (HN : (N.of_nat (Lp P - 2) < LpN P)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk P (Lp P - 2))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  assert (HL : length (blk P (Lp P - 2)) = P) by apply blk_len.
  split; [exact Hok|]. split; [exact HL|]. split; [intro E; rewrite E in HL; cbn in HL; lia|].
  destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E3. rewrite Ew_Ev, HL in E3.
  rewrite <- blkN_eq in E3 at 1. rewrite idx_blkN in E3 by exact HN. rewrite p4_Lp. lia.
Qed.
Definition joinedWord p X := X ++ pC :: pA :: rearBlock p.
Lemma zero_glue p X : 1<=p -> X<>[] ->
 forall l n r, cfgK KV [0] X l n (fz1L p 0 *> r) =
 cfgK K1 [0] (joinedWord p X) l n r.
Proof.
 intros P N l n r. rewrite <-fz1_L. unfold cfgK.
 change (cfgR l n (regV [0] X) (tc (vtail X) *> fzB p ([S1] *> r)) =
   cfgR l n (regP [0] (joinedWord p X)) (tc tE *> [S1] *> r)).
 unfold cfgR,CHr. rewrite (frozen_V_g0_ident p [0] X _ P N). reflexivity.
Qed.
Lemma zero_cost p X : 1<=p -> X<>[] ->
 cl K1 [0] (joinedWord p X)=cl KV [0] X+length (fz1L p 0).
Proof.
 intros P N. pose proof (conserve_K KV [0] X 0 (fz1L p 0) K1 [0] (joinedWord p X) 0 []
    (fun l r=>eq_ind _ (fun c=>c -[tm]->* cfgK K1 [0] (joinedWord p X) l 0 r)
      (evstep_refl _ _) _ (eq_sym (zero_glue p X P N l 0 r)))) as E.
 cbn [length] in E. lia.
Qed.
End lin3e609_zero.

Module lin3e620_ceil.
Import Individual62 lin3e422_cap lin3e213_train lin3e214_end lin3e216_room lin3e233_mark lin3e233_train lin3e366_train lin3e38_lvk lin3e401_scale
 lin3e197_span lin3e233_middle lin3e242_fall lin3e402_end lin3e403_walk lin3k_phi lin3w_wipe lin3e93_sweep.
Lemma paid_ceiling q x p j b :
 let z:=sizeD q x in let y:=p+S z in
 scales3 q x -> far_scale z p ->
 (Z.of_nat j<=76*p4 q)%Z -> (Z.of_nat b<=p4 (z3 q x))%Z ->
 (Z.of_nat (j+trainMass (S (S x))+14+b+trainMass (S (S p))+10)<=p4 y)%Z.
Proof.
 intros z y Scale Far J B.
 assert (D:q+4<=y /\ S (S x)+4<=y /\ S (S p)+4<=y /\ z3 q x+4<=y /\ 5<=y).
 { unfold y,z,sizeD,z3,scales3,far_scale in *. lia. }
 assert (E:forall k,k+4<=y -> (256*p4 k<=p4 y)%Z).
 { intros k L. pose proof (compare_p4 _ _ L). rewrite p4plus in H.
   change (p4 4) with 256%Z in H. lia. }
 pose proof (E q ltac:(lia)). pose proof (E (S (S x)) ltac:(lia)).
 pose proof (E (S (S p)) ltac:(lia)). pose proof (E (z3 q x) ltac:(lia)).
 pose proof (mass_formula (S (S x))). pose proof (mass_formula (S (S p))).
 pose proof (lin3e38_lvk.p4_lin y ltac:(lia)) as Hlin. rewrite <-p4_eq in Hlin.
 unfold scales3,far_scale in *. lia.
Qed.
Lemma paid_return q e p b I j l dst :
 scales3 q (e-2) -> lin3e233_middle.middle q I ->
 far_scale (sizeD q (e-2)) p -> (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 (Z.of_nat j<=76*p4 q)%Z -> b mod 4=1 -> paid_out q e p I b j l dst ->
 let y:=p+S (sizeD q (e-2)) in
 exists X, dst=exit4 (S y) l X 0 0inf /\ 3<=X /\
 (p4 (S (S y))<=Z.of_nat X-2 /\ Z.of_nat X<=16*p4 (S y))%Z.
Proof.
 intros Scale Middle Far Top J One H y.
 pose proof (enough_train q e I b p Scale Middle Far Top) as E.
 assert (M:bres (valueD (e-2) I-Z.of_nat b)=1).
 { unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)). lia. }
 unfold paid_out in H. cbv zeta in H. rewrite One in H.
 destruct (train_bounds _ _ _ _ _ _ Far E M (paid_ceiling _ _ _ _ _ Scale Far J Top) H) as (X & Eq & Price).
 exists X. split.
 - fold y in Eq. rewrite Eq. unfold died,exit4,lin3w_wipe.CHr,lin3e197_span.behind.
   replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) by lia. reflexivity.
 - fold y in Price. split;[pose proof (four_pos (S (S y)));lia|exact Price].
Qed.
End lin3e620_ceil.

Module lin3e620_cash.
Import lin3e27_merge lin3e214_end lin3e229_hit lin3e239_charge lin3e38_sz lin3e39_sz lin3e42_fast lin3e20_zone lin3e237_value lin3e257_div
 lin3e239_cells lin3e276_enter lin3t_round lin3b1_jump lin3e16_child lin3e9_unit lin3e190_merge lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque price3 p4.
Lemma exact_length P x g s m G :
 let q:=S (Pnx P) in let L:=mass (FO q t1) s (N.to_nat m) (N.to_nat G) in
 measured_child P x g s m ->
 15*Z.of_nat L=yield3 P x g-price3 P x g+15*(1+Z.of_N G).
Proof.
 intros q L (_ & Phi & U). pose proof (proj1 (exact_fees P x g)).
 rewrite psiO_cells in Phi. unfold L,mass,q. rewrite !Nat2Z.inj_add,lin3e239_cells.odd_cells. lia.
Qed.
Lemma incoming_size P x g : RegA P -> 4*x<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) ->
 (128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true-3-
 (128*4^Z.of_nat P*x+PEc (S P) (KR P) true)+(Z.of_N g-4)<=2048*p4 (P+P).
Proof.
 intros (R & _) X H. unfold hitValue in H. rewrite p4plus,p4_eq.
 pose proof (proj2 (charge_limits _ R)) as A.
 pose proof (A_big _ R) as B. pose proof (L_A _ R) as L.
 pose proof (n_A _ R) as D. pose proof (OGPE_R _ R) as E.
 set (a:=4^Z.of_nat P) in *.
 assert (M:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (T:128*a*x<=32*(a*a)).
 { replace (128*a*x) with (32*a*(4*x)) by ring.
   rewrite (Z.mul_assoc 32 a a). apply Z.mul_le_mono_nonneg_l;lia. }
 rewrite Z.mul_add_distr_r,Z.mul_1_l. lia.
Qed.
End lin3e620_cash.

Module lin3e620_mass.
Import lin3e213_train lin3e216_room lin3e229_hit lin3e38_lvk lin3e42_fast lin3e20_zone lin3e237_value lin3e233_middle lin3e239_cells lin3e276_enter
 lin3e233_word lin3e233_mark lin3t_round lin3b1_jump lin3e16_child lin3e82_word lin3e17_any lin3e107_cfold lin3e190_merge lin3e93_sweep lin3e620_cash.
Local Open Scope Z_scope.
Local Opaque price3 p4.
Lemma mass_upper P x g s m G :
 let q:=S (Pnx P) in
 RegA P -> 4*x<=4^Z.of_nat P -> 0<=hitValue P x (Z.of_N g) ->
 measured_child P x g s m -> Z.of_N G<=p4 q ->
 Z.of_nat (mass (FO q t1) s (N.to_nat m) (N.to_nat G))<=4096*p4 q.
Proof.
 intros q R X H T B. pose proof (exact_length _ _ _ _ _ G T) as U. fold q in U.
 pose proof (incoming_size _ _ _ R X H).
 pose proof (compare_p4 (P+P) q ltac:(unfold q,Pnx;lia)).
 pose proof (compare_p4 (pc3 P+2) q ltac:(unfold q,pc3,Pnx;lia)) as V.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q,Pnx;lia)) as A. rewrite <-p4_eq in A.
 rewrite p4_eq in V at 1. fold (FF (pc3 P)) in V.
 assert (W:(pc3 P+5<=q)%nat) by (unfold q,Pnx,pc3;lia).
 unfold yield3 in U. lia.
Qed.
Lemma odd_upper q p I W h :
 scales3 q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) W (N.of_nat h) ->
 Z.of_nat (cl K1 [0%nat] W+h)<=68*p4 q.
Proof.
 intros S0a [L U] R.
 pose proof (object_bound _ _ _ _ _ 0 S0a R) as A.
 unfold firstOdd in A. cbn [clS] in A.
 destruct R as (_ & Len & _ & V).
 unfold Eh in V. cbn [hv] in V. pose proof (Ew_ub W) as E.
 rewrite Len,<-p4_eq,fourS in E. pose proof (four_pos q). lia.
Qed.
End lin3e620_mass.

Module lin3e620_drop.
Import lin3e233_middle lin3e233_mark lin3e394_cross lin3e394_odd lin3t_round lin3b1_jump lin3e190_merge lin3e93_sweep lin3e620_mass.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 p4.
Definition fundedDrop q e b r c l s G :=
 exists j, Z.of_nat j<=76*p4 q /\ lin3e233_middle.middle q (atOdd q s G) /\
 before_drop q (e-2) (atOdd q s G) j l b r c.
Lemma price_drop q e b r c l s m G :
 scales3 q (e-2) ->
 Z.of_nat (mass (FO q t1) s (N.to_nat m) (N.to_nat G))<=8*p4 q ->
 after_db q e b r c l s m G -> fundedDrop q e b r c l s G.
Proof.
 intros Scale B (W & R & M & D).
 pose proof (lin3e620_mass.odd_upper _ _ _ _ _ Scale M R) as Cap.
 match type of D with before_drop _ _ _ ?j _ _ _ _ =>
   exists j;split;[|exact (conj M D)] end.
 lia.
Qed.
End lin3e620_drop.

Module lin3e620_marker.
Import Individual62 lin3r_rules lin3e213_train lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e402_end lin3e403_walk lin3b1_jump
 lin3t_round lin3e605_rear lin3e605_split lin3e476_step lin3e96_ind lin3e402_gate lin3e402_finish lin3e402_band lin3e610_bound lin3e93_sweep
 lin3e38_lvk lin3e620_drop lin3e620_ceil.
Lemma marker_limits y t l B dst : 10<=y -> (0<=t<=3*p4 y)%Z ->
 (Z.of_nat (B+10)<=p4 y)%Z -> outcome false y t l B dst ->
 exists v,dst=frozen y l (S v) /\ 1<=v /\ (p4 (S y)<=Z.of_nat v<=128*p4 y)%Z.
Proof.
 intros H T D (X & E & Pay). unfold evenEnd in Pay.
 change (tlen tE) with 0 in Pay.
 pose proof (lin3e38_lvk.p4_lin y ltac:(lia)) as L. rewrite <-p4_eq in L.
 destruct X as [|v];[lia|]. exists v. split;[exact E|]. rewrite fourS. lia.
Qed.
Lemma capped_marker u q e b src l a G :
 let p:=farSize false u in let z:=sizeD q (e-2) in let y:=p+S z in
 scales3 q (e-2) -> 2<=u -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> b mod 4<>1 ->
 fundedDrop q e b (right_at false u) src l a G ->
 exists v, src -[tm]->+ frozen y l (S v) /\ 1<=v /\
 (p4 (S y)<=Z.of_nat v<=128*p4 y)%Z.
Proof.
 intros p z y Scale U Size Top M (j & Cap & Mid & Before).
 change (right_at false u) with (farS (FarO u)) in Before.
 replace (FarO u) with (FarO (S (S p))) in Before by (unfold p,farSize;f_equal;lia).
 destruct (costed q e p _ b _ l src Scale Size Top Mid Before) as (dst & Path & Out).
 unfold paid_out in Out. cbv zeta in Out. fold z y in Out.
 rewrite (proj2 (Nat.eqb_neq _ _) M) in Out.
 pose proof (tail_top z p _ (proj1 Size) (cross_top _ _ _ b Scale Mid)
   ltac:(rewrite crossed_residue;exact M)) as T.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E.
 pose proof (proj1 (train_band _ _ _ (proj1 Size) E)) as L.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D.
 fold z y in D. pose proof (four_pos p). pose proof (four_pos y).
 destruct (marker_limits y _ _ _ _ ltac:(unfold y;destruct Size;lia)
   (conj (Z.le_trans _ _ _ (Z.mul_nonneg_nonneg 4 _ ltac:(lia) (Z.lt_le_incl _ _ (four_pos p))) L) T) D Out)
   as (v & -> & Result).
 exists v. exact (conj Path Result).
Qed.
End lin3e620_marker.

Module lin3e612_under.
Import Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e138_life1 lin3m1_shed lin3e12_place lin3d27_death lin3d26_debris lin3d25_comp
 lin3d40_hp lin3d26_walk.
Lemma wake_stack p D l m G g r : 2<=p -> D<>[] ->
 Z.of_nat G=(Uout (p-1)+Kd (p-1)+Z.of_nat g)%Z ->
 cfgR (ls (ls (base l m) (stk D)) [2;6*Lp p-1]) 2
  (enc (phiO (p-1) (2*Lp (p-1)-2))) (tc t1 *> [S0]^^G *> r) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp p-3) *> fbehind1 p g r).
Proof.
 intros Hp N E. pose proof (Lp_pos p) as L.
 pose proof (death_walk (p-1) (base l m) (stk D) [] [6*Lp p-4] 2 G r
    ltac:(lia) (stk_ge2 D) ltac:(lia)) as T.
 rewrite app_nil_r in T. change (lin3d26_debris.dstk [6*Lp p-4]) with [2;3+(6*Lp p-4)] in T.
 replace (3+(6*Lp p-4)) with (6*Lp p-1) in T by lia.
 replace (Z.to_nat (Z.of_nat G-Uout (p-1)-Kd (p-1))) with g in T by lia.
 unfold wlist in T. cbn [app List.hd List.tl] in T.
 change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T. rewrite rs_rep in T.
 assert (M:List.map S (Mdeath (p-1) 2)=dtr p).
 { unfold dtr. destruct p as [|[|p]];try lia.
   replace (S (S p)-1) with (S p) by lia. reflexivity. }
 rewrite M in T. unfold fw in T.
 rewrite (lin3d0_closure.fw_walk _ _ _ (walk_stk D (repeat Tp (S (6*Lp p-4))) N eq_refl)) in T.
 rewrite rs_app in T. change (tl0 (repeat Tp (S (6*Lp p-4)))) with (repeat Tp (6*Lp p-4)) in T.
 rewrite rs_rep,zeros_r in T. replace (S (6*Lp p-4)) with (6*Lp p-3) in T by lia.
 apply progress_evstep. exact T.
Qed.
End lin3e612_under.

Module lin3e612_walk.
Import Individual62 lin3r_rules lin3e51_vb lin3e51_blife lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e138_life1 lin3s3_fdesc lin3c1_entry
 lin3e612_life lin3e612_under.
Lemma child_walk p Y : 2<=p -> Tp::T1::Y=enc (phiO p (2*Lp p-2)) ->
 forall N g, N+rl (Tp::T1::Y)=8*Lp p+4*p+9 ->
 forall D l m r, D<>[] ->
 CBr (base l m) (stk (D++[0])) [] ([S1] *> rs (T1::Y) ([S1] *> [S0]^^(N+g) *> r)) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp p-3) *> fbehind1 p g r).
Proof.
 intros Hp EY N g HN D l m r HD.
 rewrite stk_snoc. change (0+2) with 2.
 pose proof (Lp_ge5 p ltac:(lia)) as HL. pose proof (Lp_ge5 (p-1) ltac:(lia)) as HL1.
 assert (ELp:Lp p=4*Lp (p-1)+1) by (replace p with (S (p-1)) at 1 by lia;reflexivity).
  destruct (conjO p (2 * Lp p - 2) t1 (or_intror eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp p - 2 - 1) with (2 * Lp p - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  destruct (conjO (p - 1) (2 * Lp (p - 1) - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp (p - 1) - 1 - 1) with (2 * Lp (p - 1) - 2) in Hc1 by lia.
  pose proof (level_cost_one p (2 * Lp p - 3) c1 Hp ltac:(lia) Hc1) as LC.
  pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. pose proof (Lp_ge (p - 1)) as HG.
  set (b := usedF (FO p t1) (2 * Lp p - 3) (2 * Lp p - 3) + usedEnd (FO p t1) + c1) in *.
  set (D' := 8 * Lp (p - 1) + 4 * (p - 1) + 9 - clO (p - 1) (2 * Lp (p - 1) - 2)).
  unfold clO in LC, BD.
  assert (EN : N = c0 + (b + D')) by (unfold D', clO; lia).
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, <- !Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (stk D)) 2) Y t1 _ t1 c0 ([S0]^^(b + (D' + g)) *> r) Hc0)|].
  destruct (fstep p t1 (2 * Lp p - 3) 2 (b + (D' + g)) (ls (base l m) (stk D)) r _ _ c1 (or_intror eq_refl) Hp ltac:(lia) Hc1 ltac:(fold b; lia))
    as (_ & _ & R1).
  fold b in R1.
  eapply evstep_trans; [exact R1|].
  replace (b + (D' + g) - b) with (D' + g) by lia.
  replace (6+3*(2*Lp p-3)+2) with (6*Lp p-1) by lia.
  apply wake_stack;[lia|exact HD|].
  pose proof (enough_child (p-1) ltac:(lia)). unfold clO in H. unfold D'. lia.
Qed.
End lin3e612_walk.

Module lin3e612_core.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec
 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e107_frzv lin3e138_life1 lin3e612_walk.
Section FrzV.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Lemma wake_touch_one D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind1 p' g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (child_walk p' Y Hp EY N g HN (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End FrzV.
End lin3e612_core.

Module lin3e612_contact.
Import Individual62 lin3r_rules lin3e51_blife lin3r_round lin3k_phi lin3b1_jump lin3e138_life1 lin3e136_gap lin3e82_word lin3e107_cfold lin3e51_wakef
 lin3e51_vbf lin3e213_train lin3e401_scale lin3e401_first lin3e612_core lin3e44_reach lin3e93_sweep lin3e612_bound.
Definition waiting q p I :=
 ((-I-1+4*p4 q)/2-Z.of_nat (6*Lp p-3))%Z.
Lemma rear_split_one p : 2<=p ->
 exists Y N, Tp::T1::Y=enc (phiO p (2*Lp p-2)) /\
 fzr (S p)=T0::T1::Y /\ N+rl (Tp::T1::Y)=8*Lp p+4*p+9.
Proof.
 intro P. destruct (fzr_split (S p) ltac:(lia)) as (Y & A & E).
 replace (S p-1) with p in A by lia.
 exists Y,(8*Lp p+4*p+9-rl (Tp::T1::Y)). split;[exact A|]. split;[exact E|].
 pose proof (clO_le p (2*Lp p-2)). pose proof (lin3e51_blife.Lp_ge p).
 unfold clO in *. rewrite A. lia.
Qed.
End lin3e612_contact.

Module lin3e621_count.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm lin3e88_dec
 lin3e88_pure lin3e88_law lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e107_frzv.
Lemma count_preV_core D0 B lo g m : Forall (fun x => x <= 1) D0 -> lo <= 2 -> 1 <= g <= 3 -> Inv (B ++ [lo; 0]) -> potD 1 (B ++ [lo; 0]) <= m ->
  exists j l K1c B' lo', j <= m /\ l <= 1 /\ AK (0 :: l :: K1c) /\ st (0 :: l :: K1c) = fin (B ++ [lo; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: l :: K1c)) <= m /\
    mcontact (enc (2 :: D0 ++ B')) (tailOf lo') g = Some (enc (2 :: D0 ++ rev K1c ++ vdg l g), vT g, vc g) /\
    forall l0 n r, cfgR l0 n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 Hlo Hg HI Hm.
  assert (Hne : B ++ [lo; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT D0 m (B ++ [lo; 0]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V D0 H0 _ _ _ P0 _ _ eq_refl Hlo) as (B' & lo' & EB & Hl' & R).
  assert (E' : dsc [] ((D0 ++ B') ++ [lo'; 0]) = DEnd (K1 ++ rev D0)).
  { rewrite <- app_assoc, <- EB, (dsc_push D0 H0 [] D'), app_nil_r. exact P5. }
  assert (LD : length D' = length B + 2) by (rewrite P3, length_app; cbn [length]; lia).
  destruct (vend _ _ _ g Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  destruct K1 as [|k [|k2 K1c]]; [cbn [length] in P8; lia|cbn [length] in P8; lia|].
  cbn [app] in EK. injection EK as -> -> EK.
  exists j, l, K1c, B', lo'. split; [exact Hj|]. split; [exact Hl|]. split; [exact P6|]. split; [congruence|].
  split; [cbn [length] in P8; lia|]. split; [lia|]. split; [|exact R].
  change (enc (2 :: D0 ++ B')) with (Tp :: T1 :: enc (D0 ++ B')). cbn [mcontact]. rewrite HS, HM, (v2W_walk l g Kc Hl Hg).
  rewrite <- EK, rev_app_distr, rev_involutive, <- app_assoc. reflexivity.
Qed.
Lemma count_preV00 B m : Inv (B ++ [0; 0]) -> potD 1 (B ++ [0; 0]) <= m ->
  exists j K1c B' lo', j <= m /\ AK (0 :: 0 :: K1c) /\ st (0 :: 0 :: K1c) = fin (B ++ [0; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: 0 :: K1c)) <= m /\
    mcontact (enc (2 :: B')) (tailOf lo') 1 = Some (enc (2 :: rev K1c ++ [2]), t1, 0) /\
    forall l0 n r, cfgR l0 n (enc (2 :: B)) (tc t11 *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: B')) (tc (tailOf lo') *> r).
Proof.
  intros HI Hm.
  assert (Hne : B ++ [0; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [0; 0]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V [] ltac:(constructor) _ _ _ P0 _ _ eq_refl ltac:(lia)) as (B' & lo' & EB & Hl' & R).
  destruct (tch_last00 [] _ _ _ P0 B eq_refl) as (B2 & EB2).
  cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (E' : dsc [] (B' ++ [lo'; 0]) = DEnd K1) by (rewrite <- EB; exact P5).
  assert (LD : length D' = length B + 2) by (rewrite P3, length_app; cbn [length]; lia).
  destruct (vend _ _ _ 1 Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  assert (E2 : exists K', K1 = 0 :: 0 :: K') by (rewrite EB2 in P5; exact (dsc_end00 _ _ _ P5)).
  destruct E2 as (K' & EK2). rewrite EK2 in EK. injection EK as <- <-.
  subst K1.
  exists j, K', B', lo'. split; [exact Hj|]. split; [exact P6|]. split; [congruence|].
  split; [cbn [length] in P8; lia|]. split; [lia|]. split; [|exact R].
  change (enc (2 :: B')) with (Tp :: T1 :: enc B'). cbn [mcontact]. rewrite HS, HM, (v2W_walk 0 1 K' ltac:(lia) ltac:(lia)).
  reflexivity.
Qed.
Lemma count_preP2 B m T : Inv (B ++ [2]) -> potD 1 (B ++ [2]) <= m ->
  exists j K3 D', j <= m /\ AK (0 :: K3) /\ st (0 :: K3) = fin (B ++ [2]) /\ length K3 = length B /\ potD 1 (rev (0 :: K3)) <= m /\
    sweepE [3] (enc D') = End (stkL (0 :: K3)) /\
    forall l n r, cfgR l n (enc (2 :: B ++ [2])) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D')) (tc T *> r).
Proof.
  intros HI Hm. assert (Hne : B ++ [2] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [2]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_last2 [] _ _ _ P0 B 2 eq_refl (or_intror eq_refl)) as (B' & x' & EB & Hx). cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (LD : length D' = length B + 1) by (rewrite P3, length_app; cbn [length]; lia).
  destruct K1 as [|k K2]; [cbn [length] in P8; lia|].
  assert (k = 0).
  { rewrite EB in P5. destruct Hx as [-> | ->]; [destruct (dsc_end0 _ _ _ P5) as (K' & EK)|destruct (dsc_end2 _ _ _ P5) as (K' & EK)]; congruence. }
  subst k. exists j, K2, D'. split; [exact Hj|]. split; [exact P6|]. split; [congruence|]. split; [cbn [length] in P8; lia|]. split; [lia|].
  split; [exact (sweep_end _ _ P5)|]. intros l n r. exact (tch_P [] T ltac:(constructor) _ _ _ P0 l n r).
Qed.
Theorem count_finish T Hd Dn m q : T = tE \/ T = t1 -> hok Hd = true -> Inv Dn -> potD 1 Dn <= m -> length Dn = 2 * q + 1 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 12 * Z.of_nat q <= 2 * fs Dn)%Z ->
  exists Z k c, k <= m + 1 + 3*q /\ okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Ew Z = 2 * fs Dn - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ Dn)) (tc T *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc T *> r).
Proof.
  intros HT HH HI Hm HL Hq HF.
  destruct (gnorm T Hd HT (hok_le Hd HH) m Dn Hm HI ltac:(lia)) as (k1 & c1 & D' & Hk & Hc & P1 & P2 & P3 & P4 & R).
  destruct (PF_form D' P1) as (Hd2 & W & -> & L1 & L2).
  assert (Hd2 = []) by (destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [reflexivity|lia|lia]). subst Hd2. cbn [app length] in *.
  assert (LW : length W = q) by lia.
  destruct (fin_dg0 W) as [A _]. fold (fs (dg W ++ [0])) in A.
  assert (HWne : W <> []) by (intro E; subst W; cbn in LW; lia).
  destruct (norm_run false T Hd W) with (l := const s0) (n := 0) (r := const s0) as (_ & A1 & A2 & A3 & A4 & A5 & A6 & _);
    [exact HH|exact HT|exact HWne|lia|].
  set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *.
  exists Z, (k1 + k), (c1 + ckW W Z). split.
  { pose proof (tnorm_le (3 * length W) W). unfold k. lia. }
  split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros l n r. rewrite zsplit. eapply evstep_trans; [apply progress_evstep; apply R|].
  destruct (norm_run false T Hd W l (3 * k1 + n) r HH HT HWne ltac:(lia)) as (R2 & _). cbn [rin tin] in R2.
  fold k in R2. fold Z in R2. replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. exact R2.
Qed.
End lin3e621_count.

Module lin3e621_turn.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec
 lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e107_frzv lin3e138_life1 lin3e612_core lin3e621_count.
Lemma covers_both a b c : 1<=b -> a<=b*a /\ a<=b*(a+c).
Proof.
 intro H. split;nia.
Qed.
Section FrzV.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Lemma count_first B0 lo P0 : lo <= 2 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (6 <= fst (fin (B0 ++ [lo; 0%nat])))%Z -> (0 <= snd (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j K3, j<=P0+2*mvn (length B0) P0+3 /\ Inv (rev K3) /\ (2 * fs (rev K3) = snd (fin (B0 ++ [lo; 0%nat])) + 1)%Z /\ length K3 = length B0 + 1 /\
    potD 1 (rev K3) <= mvn (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^1 *> lin3e107_frzv.fzV Y ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind1 p' g r).
Proof.
  intros Hlo HS1 HS2 HS3 HS4.
  destruct (count_preV_core [] B0 lo 1 P0 ltac:(constructor) Hlo ltac:(lia) HS1 HS2)
    as (j & l & K1c & B' & lo' & Bj & Hl & B1 & B2 & B3 & B4 & EM & R1).
  rewrite <- B2 in HS3, HS4.
  destruct (dn_vA l K1c P0 Hl B1 HS3 HS4 B4) as (I1 & I2 & I3).
  set (m1 := 2 * length K1c * P0 + 4 * (length K1c + 1)) in *.
  destruct (count_preV00 (rev K1c ++ [l + 2]) m1 I1 I3) as (j2 & K2c & B2' & lo2' & Bj2 & C1 & C2 & C3 & C4 & EM2 & R2).
  assert (LK2 : length K2c = length K1c + 1) by (rewrite C3, length_app, length_rev; cbn [length]; lia).
  assert (C5 : (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z) by (rewrite C2, I2; cbn [fst]; clear - HS4; lia).
  destruct (dn_vB K2c m1 C1 C5 C4) as (J1 & [J2 J2'] & J3).
  set (m2 := 2 * length K2c * m1 + 4 * (length K2c + 1)) in *.
  destruct (count_preP2 (rev K2c) m2 t1 J1 J3) as (j3 & K3 & D3 & Bj3 & E1 & E2 & E3 & E4 & E5 & R3).
  destruct (dn_vC K3 m2 E1 E4) as (F1 & F2 & F3).
  exists (j3 + 1 + (1 + j2) + (1 + j)), K3. split.
  { assert (M:m1<=2*length K2c*m1) by (apply (proj1 (covers_both m1 (2*length K2c) 0 ltac:(rewrite LK2;lia)))).
    assert (N0:m2<=mvn (length B0) P0).
    { unfold mvn. rewrite <-B3. fold m1.
      replace (length K1c+2) with (length K1c+1+1) by lia.
      rewrite <-LK2. fold m2. apply (proj2 (covers_both m2 (2*length K2c) 1 ltac:(rewrite LK2;lia))). }
    assert (M2:m1<=m2) by (unfold m2;lia). lia. }
  split; [exact F1|].
  split; [rewrite F2, E2, <- B2; rewrite C2, I2 in J2'; cbn [snd fst] in J2'; lia|].
  split; [rewrite E3, length_rev; lia|].
  split.
  { assert (LK3 : length K3 = length K2c) by (rewrite E3, length_rev; reflexivity).
    unfold mvn. subst m2 m1. rewrite LK3, LK2, B3 in F3. replace (length B0 + 2) with (length B0 + 1 + 1) by lia. exact F3. }
  intros l0 n r. cbn [app] in R1, EM.
  eapply evstep_trans; [apply R1|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S1] *> rs (T1 :: T0 :: T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)) EM) as RC.
  cbn [vdg vT vc] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  change (tc t1 *> [S1] *> rs (T1 :: T0 :: T1 :: Y) ([S1] *> [S0]^^(N + g) *> r))
    with (tc t11 *> [S0]^^1 *> mk6 *> [S0]^^0 *> rs (T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)).
  eapply evstep_trans; [apply R2|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j2 + (3 + (3 * j + n))) (rs (T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)) EM2) as RC2.
  eapply evstep_trans; [apply progress_evstep; exact RC2|].
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (wake_touch_one p' Y Hp EY N g HN D3 K3 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j2) + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j2 + (3 + (3 * j + n)))))) by (clear;lia).
  apply evstep_refl.
Qed.
Theorem count_frozen h X : h <= 1 -> X <> [] -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mvn (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mvn (2 * length X) (length X) + 1) + 12 * length X + 3 <= 6 * Lp p' ->
  exists Z k c, k<=6*Lp p' /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - 1) - 1 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mvn (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^1 *> lin3e107_frzv.fzV Y ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind1 p' g r).
Proof.
  intros Hh HX HE HS HR. destruct (snoc_ex X HX) as (u & y & EX).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  assert (ED : [h] ++ dg X ++ [0] = ([h] ++ dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length ([h] ++ dg u ++ [phi_ y]) = 2 * length X).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (count_first ([h] ++ dg u ++ [phi_ y]) (plo y) (length X) (plo_le y) S1 S2
              ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & Bj & F1 & F2 & F3 & F4 & R1).
  rewrite LB in Bj,F3, F4.
  destruct (count_finish tE [] (rev K3) (mvn (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(rewrite length_rev; (clear - F3;lia)) LX ltac:(h01 h; (clear - F2 HS S4;lia))) as (Z & k & c & Bk & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [lia|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; (clear - A4 F2 S3 S4;lia)|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p' - 3) with (c + (6 * Lp p' - 3 - c)) at 1 by (clear - A3 A5 HR LX;lia). rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by (clear;lia). apply (R l0 (3 * j + n) _).
Qed.
End FrzV.
End lin3e621_turn.

Module lin3e621_contact.
Import Individual62 lin3r_rules lin3k_phi lin3b1_jump lin3e138_life1 lin3e136_gap lin3e82_word lin3e107_cfold lin3e51_wakef lin3e213_train
 lin3e401_scale lin3e401_first lin3e44_reach lin3e93_sweep lin3e612_bound lin3e612_contact lin3e621_turn lin3e88_pure.
Theorem sized_one q p I W G l n :
 64<=p -> far_scale q (S p) -> enoughV q (S p) I -> bres I=1 ->
 Rep (KV,[0],q,I) W G ->
 exists T U m, Rep (KE,[],q,waiting q p I) T U /\
 m+cl KE [] T+N.to_nat U<=n+cl KV [0] W+N.to_nat G+24*Lp p+9*q+8 /\
 cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB (S p) ([S1] *> 0inf)) -[tm]->*
 cfgS (KE,[],q,waiting q p I) T l m ([S0]^^(N.to_nat U) *> fbehind1 p 0 0inf).
Proof.
 intros P (_ & Q & D) (_ & Low & High) M R.
 pose proof (mvn_margin q p P Q) as Z0.
 pose proof (p4_Lp p) as LP. rewrite fourS in LP.
 rewrite (fourS (S (S p))),(fourS (S p)),(fourS p) in Low,High.
 rewrite (fourS q) in High.
 assert (V:lval [0] q I=(I+1)%Z).
 { unfold lval. rewrite M. change (hv [0]) with 0%Z. lia. }
 destruct (landingC KV [0] q I W G R ltac:(lia)) as (X & NE & L & E & T & Path).
 rewrite M in E,Path.
 destruct (rear_split_one p ltac:(lia)) as (Y & N & F & Eq & J).
 unfold cost1 in Z0.
 destruct (count_frozen p Y ltac:(lia) F N 0 J 0 X ltac:(lia) NE ltac:(lia)
    ltac:(rewrite L,<-p4_eq;lia) ltac:(rewrite L;lia))
    as (Z1 & k & c & Bound & _ & _ & H & A & B & Run).
 rewrite L in H,A,B. rewrite <-p4_eq in A.
 specialize (Run l).
 destruct (Path l n (fzB (S p) ([S1] *> 0inf))) as (a & Step & Paid).
 specialize (Run a 0inf). rewrite lin3e44_reach.zeros_blank in Run.
 exists Z1,(N.of_nat (6*Lp p-3-c)),(3*k+a). split.
 - unfold Rep. split;[intro K;rewrite K in H;cbn in H;lia|].
   split;[exact H|]. split;[reflexivity|]. unfold waiting. lia.
 - split.
   + rewrite Nat2N.id,cl_P by (try discriminate;reflexivity).
     change (hc []) with 0. change (tlen (kT KE)) with 0.
     pose proof (lin3e88_pure.cellsW_le Z1). lia.
   + rewrite Nat2N.id. eapply evstep_trans;[exact Step|].
   unfold fzB. rewrite Eq. exact Run.
Qed.
End lin3e621_contact.

Module lin3e618_counter.
Import Individual62 lin3e93_sweep lin3e107_cfold lin3e111_conv lin3e608_fold lin3e17_any lin3e82_word.
Local Opaque p4 lin3e197_guard.minGap lin3e91_chain.thrD lin3e573_guard.nextHeight lin3e35_kap.P0K.
Lemma counter_bound s W G (n:nat) obj len k Hd q I :
 Rep s W G -> StepOKC s obj len (k,Hd,q,I) ->
 (I<=p4 (S q))%Z.
Proof.
 intros R X. destruct (X W G R 0inf n 0inf) as (Y & D & a & (_ & Len & _ & Val) & _).
 pose proof (Ew_ub Y) as B. unfold Eh in Val. rewrite Len,<-p4_eq in Val,B.
 assert (H:(0<=hv Hd)%Z) by (destruct Hd as [|h [|j tl]];cbn [hv];lia).
 pose proof (Z.mul_nonneg_nonneg _ _ H (Z.lt_le_incl _ _ (p4_pos (S q)))). lia.
Qed.
Theorem gate_counter m bare q total I src :
 foldGate m bare q total I src -> (I<=p4 (S q))%Z.
Proof.
 intros [p s W G n obj len h J R A B H U F|p s W G n obj len c r J R A B O Q C Cost F].
 - exact (counter_bound _ _ _ n _ _ _ _ _ _ A B).
 - exact (counter_bound _ _ _ n _ _ _ _ _ _ A B).
Qed.
End lin3e618_counter.

Module lin3e612_large.
Import Individual62 lin3e116_abs lin3e0_fastphi lin3e17_val lin3e51_sweepv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem absorb_large Hd q Iv p (o : bool) (g : N) : 16*Z.of_nat q+24<=2*4^Z.of_nat (S (S p))-2 -> 4*Z.of_nat q+8<=lval Hd q Iv ->
  8 * 4 ^ Z.of_nat (S p) <= 15 * lval Hd (S q) (I1of Iv p) ->
  vobj (KE, Hd, q, Iv) (if o then OA (dtsN (S (S p))) g else OT (dtsN (S (S p))) g) =
  Some (if o then (KV, Hd, (3 + (S p + S q))%nat, 64 * trv (S p) (I1of Iv p) + 80 - Z.of_N g)
        else (K1, Hd, (2 + (S p + S q))%nat, 16 * trv (S p) (I1of Iv p) + 16 - Z.of_N g)).
Proof.
  intros Hb3 HL HT.
  assert (E1 : vmk (KE, Hd, q, Iv) (6 * lin3e0_fastphi.LpF (S p)) = Some (KE, Hd, S q, I1of Iv p)).
  { unfold vmk, I1of. rewrite sixLz. cbv zeta.
    repeat match goal with |- context[(?a <=? ?b)%Z] =>
      rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
    destruct (bres Iv) as [|[|[|[|b]]]];reflexivity. }
  assert (Hb1 : bres (I1of Iv p) = 2%nat) by (apply bres2, bres_step).
  assert (E2 : vtrain (KE, Hd, q, Iv) (dtsN (S (S p))) = Some (KE, Hd, (S p + S q)%nat, trv (S p) (I1of Iv p))).
  { rewrite dtsN_S. cbn [vtrain]. rewrite E1. rewrite (vtrain_dts KE (or_intror eq_refl) Hd p (S q) _ Hb1).
    rewrite (thr_suff p (lval Hd (S q) (I1of Iv p)) HT). reflexivity. }
  pose proof (lval_trv Hd p (S q) _ Hb1) as EL.
  assert (E16 : 16 ^ Z.of_nat (S p) = 4 ^ Z.of_nat (S p) * 4 ^ Z.of_nat (S p)).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  assert (Ha : 1 <= 4 ^ Z.of_nat (S p)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)); lia).
  assert (HLe : 0 <= lval Hd (S p + S q) (trv (S p) (I1of Iv p))).
  { rewrite E16 in EL. revert EL HT Ha. generalize (4 ^ Z.of_nat (S p)), (lval Hd (S q) (I1of Iv p)),
      (lval Hd (S p + S q) (trv (S p) (I1of Iv p))). clear. intros a L1 L2 EL HT Ha. nia. }
  assert (E3 : (0 <=? lval Hd (S p + S q) (trv (S p) (I1of Iv p))) = true) by (apply Z.leb_le; exact HLe).
  destruct o; cbn [vobj]; rewrite E2; unfold vend; rewrite (bres_trv p (I1of Iv p)), E3; reflexivity.
Qed.
End lin3e612_large.

Module lin3e612_guard.
Import Individual62 lin3e136_gap lin3e82_word lin3e17_val lin3e116_abs lin3e213_train lin3e401_scale lin3e401_first lin3e51_sweepv lin3e93_sweep
 lin3e612_contact lin3e612_bound lin3e611_train lin3e612_large.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 bres lin3k_phi.Lp.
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
 destruct p as [|[|p]];try lia.
 set (J:=waiting q (S (S p)) I) in *.
 assert (L:4*Z.of_nat q+8<=lval [] q J) by (unfold lval;cbn [hv];lia).
 assert (H:8*4^Z.of_nat (S p)<=15*lval [] (S q) (I1of J p)).
 { unfold lval. cbn [hv]. unfold I1of. rewrite <-!p4_eq.
   rewrite fourS in U. rewrite (fourS (S p)). pose proof (four_pos (S p)). lia. }
 pose proof (absorb_large [] q J p true 0%N ltac:(rewrite <-p4_eq;lia) L H) as F.
 change (vobj (KE,[],q,J) (OA (dtsN (S (S p))) 0)=
    Some (KV,[],(3+(S p+S q))%nat,64*trv (S p) (I1of J p)+80-Z.of_N 0)) in F.
 change (Z.of_N 0) with 0 in F. rewrite Z.sub_0_r in F. unfold endSize. replace (S (S p)+q)%nat with (S p+S q)%nat by lia.
 replace (trv (S (S p)) J) with (trv (S p) (I1of J p)).
 - exact F.
 - change (trv (S p) (I1of J p)=trv (S p) (4*J+6-2*4^Z.of_nat (S (S p)))).
   f_equal. unfold I1of. ring.
Qed.
End lin3e612_guard.

Module lin3h102_exit.
Import lin3r_rules lin3r_round lin3e82_word lin3e107_cfold lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e394_cross lin3e116_abs
 lin3e213_train lin3e401_first lin3e401_through lin3e401_scale lin3e126_foldz lin3e136_fs lin3e402_end lin3e402_band lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition iceOut (one:bool) y (t:Z) l B dst :=
 exists X, if one then
   dst=lin3w_wipe.CHr l [] (repeat Tp X) (lin3e52_even.fzV (3+y) 0inf) /\
   (Z.of_nat X=Z.of_nat (B+14)+64*t+152-4*Z.of_nat (3+y))%Z
 else
   dst=died (S y) l X /\
   (Z.of_nat X=Z.of_nat (B+14)+16*t+16+p4 (S (2+y))-4*Z.of_nat (2+y)-4)%Z.
Lemma db_one y t g :
 (Z.of_nat y+8<=t+2)%Z -> (32*Z.of_nat y+72<=Z.of_N g)%Z -> bres t=2 ->
 vend (K1,[],y,t) false g=Some (KV,[],3+y,(64*t+152-Z.of_N g)%Z).
Proof.
 intros A B M. unfold vend,lval. cbv zeta. rewrite M. cbn [Nat.even hv].
 change (Z.of_nat 2) with 2%Z.
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end. reflexivity.
Qed.
Lemma db_even y t g :
 (0<=t)%Z -> bres t=2 ->
 vend (KE,[0],y,t) false g=Some (K1,[0],2+y,(16*t+16-Z.of_N g)%Z).
Proof.
 intros A M. unfold vend,lval. cbv zeta. rewrite M. cbn [hv].
 change (Z.of_nat 2) with 2%Z.
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end. reflexivity.
Qed.
Theorem finish_ice q p I W G l n :
 let y:=p+S q in let t:=trv p (pairV q p I) in let s:=outV q p I in
 far_scale q p -> enoughV q p I -> Rep s W G ->
 exists dst, cfgS s W l n ([S0]^^(N.to_nat G) *> lin3e50_btrain.Db *> 0inf) -[tm]->+ dst /\
 iceOut (Nat.eqb (bres I) 1) y t l (n+clS s W+N.to_nat G) dst.
Proof.
 intros y t s Scale E R.
 pose proof (train_band _ _ _ (proj1 Scale) E) as (Low & High).
 pose proof (clearance _ _ Scale) as (AE & A1).
 fold y t in Low,High,AE,A1.
 assert (M:bres t=2).
 { unfold t. destruct p as [|p];[destruct Scale;lia|apply bres_trv]. }
 set (g:=Z.to_N (2*p4 p)).
 pose proof (four_pos p) as P0.
 assert (Eq:Z.of_N g=(2*p4 p)%Z) by (unfold g;lia).
 assert (N1:(0<=mdvZ (Z.of_nat y))%Z) by (unfold mdvZ;nia).
 unfold s,outV,branchK,branchH in R |- *. fold y t in R |- *.
 destruct (Nat.eqb (bres I) 1).
 - pose proof (db_one y t g ltac:(lia) ltac:(lia) M) as Test.
   destruct (freeze_V_blank _ _ _ (3+y) (64*t+152-Z.of_N g)%Z ltac:(lia)
     (vendC_ok _ _ _ _ Test) ltac:(lia) W G R l [] n) as (X & Run & Price).
   eexists. split.
   + rewrite zinf in Run. exact Run.
   + exists X. split;[reflexivity|]. rewrite Price. cbn [length endc]. change (length lin3e50_btrain.Db) with 14. lia.
 - pose proof (db_even y t g ltac:(lia) M) as Test.
   destruct (death_1_blank _ _ _ (2+y) (16*t+16-Z.of_N g)%Z ltac:(lia) 0
     (vendC_ok _ _ _ _ Test) ltac:(lia) W G R l n) as (X & Run & Price).
   eexists. split.
   + rewrite zinf in Run. exact Run.
   + exists X. split;[unfold died;replace (2+y-1) with (S y) by lia;reflexivity|].
     rewrite Price. change (length (endc false)) with 14. lia.
Qed.
Definition ice_paid q e p I b j l dst :=
 let x:=e-2 in let z:=sizeD q x in
 let J:=(valueD x I-Z.of_nat b)%Z in
 iceOut (Nat.eqb (b mod 4) 1) (p+S z) (trv p (pairV z p J)) l
  (j+trainMass (S (S x))+14+b+trainMass (S (S p))) dst.
Theorem ice_exit q e p I b j l src :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j l b (lin3h84_ice.iceFar (S (S p))) src ->
 exists dst, src -[tm]->+ dst /\ ice_paid q e p I b j l dst.
Proof.
 intros Scale Size Top Mid (W & n & g & RepW & Eq & Room & Cost & Bal).
 set (x:=e-2) in *. set (z:=sizeD q x) in *.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. fold x z in E.
 destruct (vtrainC_ok _ _ _ (through_far z p _ E) W _ RepW l n (lin3e50_btrain.Db *> 0inf))
   as (Y & h & v & RepY & Run & Count).
 rewrite Nat2N.id,dts_dtsN in Run. rewrite Nat2N.id in Count.
 destruct (finish_ice _ _ _ Y h l v Size E RepY) as (dst & Move & Out).
 exists dst. split.
 - rewrite Eq. unfold lin3h84_ice.iceFar. exact (evstep_progress_trans _ _ _ _ Run Move).
 - assert (H:bres (valueD x I-Z.of_nat b)=b mod 4).
   { unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)).
     pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). lia. }
   rewrite Count,H in Out. unfold ice_paid. fold x z.
   replace (j+trainMass (S (S x))+14+b) with (n+cl KV [0] W+g) by lia.
   exact Out.
Qed.
End lin3h102_exit.

Module lin3e624_gate.
Import lin3r_rules lin3e107_cfold lin3e213_train lin3e214_end lin3e116_abs lin3e233_middle lin3e292_room lin3e292_train lin3e292_choose lin3e402_gate
 lin3e402_end lin3e402_finish lin3e126_dv lin3e624_price lin3e126_foldz lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem v_finish o q p I W G l n :
 let w:=widthAt o p in let y:=heightAt o q p in let t:=vBill o q p I in
 let s:=lane o y t in
 separation q p -> lin3e233_middle.middle q I -> Rep s W G ->
 exists dst, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ dst /\
 outcome o y t l (n+clS s W+N.to_nat G) dst.
Proof.
 intros w y t s A M R. unfold s in R |- *.
 destruct (lin3e624_price.v_bill o q p I A M) as (Low & High). fold w y t in Low,High.
 assert (P:20<=w /\ q<=3*w /\ w+5<=q) by (unfold w,widthAt;destruct A;destruct o;lia).
 pose proof (scale_square w ltac:(lia)) as SQ.
 assert (H:y=w+S q) by reflexivity.
 assert (M0:bres t=2).
 { unfold t,vBill. fold w. destruct w;[lia|apply bres_trv]. }
 set (g:=Z.to_N (2*p4 w)).
 assert (Z0:(Z.of_nat y<=4*Z.of_nat w+1)%Z) by lia.
 assert (Eq:Z.of_N g=(2*p4 w)%Z) by (unfold g;pose proof (four_pos w);lia).
 unfold lane,tag,headAt in R |- *. unfold vLimit in High.
 pose proof (four_pos y).
 destruct o.
 - destruct (one_gate y t g ltac:(lia) ltac:(unfold mdvZ;nia) M0 ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_one y t g W G l n Test Bound ltac:(lia) R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
 - destruct (even_gate y t g ltac:(lia) ltac:(unfold mdeZ;nia) M0 ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_even y t g W G l n Test Bound R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
Qed.
End lin3e624_gate.

Module lin3e683_rank.
Import Individual62 lin3e126_foldz lin3e93_sweep.
Definition rank (s:sst) :=
 let '(k,_,q,_):=s in q+match k with KV=>0 | _=>2 end.
Ltac price_branches H :=
 repeat (match type of H with
 | (if ?c then _ else _)=_ => destruct c
 | (match ?c with _ => _ end)=_ => destruct c end;try discriminate H);
 injection H as <-;cbn [rank];lia.
Lemma marker_rank s h t :
 vmk s h=Some t -> rank s+1<=rank t<=rank s+2.
Proof.
 destruct s as [[[k hd] q] I]. unfold vmk. cbv zeta. intro H.
 destruct k;destruct hd as [|x [|y hd]];price_branches H.
Qed.
Lemma train_rank hs : forall s t,vtrain s hs=Some t ->
 rank s+length hs<=rank t<=rank s+2*length hs.
Proof.
 induction hs as [|h hs IH];intros s t H;cbn [vtrain] in H.
 - injection H as <-. cbn [length]. lia.
 - destruct (vmk s h) as [u|] eqn:B;[|discriminate].
   pose proof (marker_rank _ _ _ B). pose proof (IH _ _ H). cbn [length]. lia.
Qed.
Lemma end_rank s o g t :
 vend s o g=Some t -> rank s+1<=rank t<=rank s+3.
Proof.
 destruct s as [[[k hd] q] I]. unfold vend. cbv zeta. intro H.
 destruct k,o;destruct hd as [|x [|y hd]];price_branches H.
Qed.
Lemma v_end_rank s g t :
 vendV s g=Some t -> rank s+1<=rank t<=rank s+3.
Proof.
 destruct s as [[[k hd] q] I]. unfold vendV. cbv zeta. intro H.
 destruct k;destruct hd as [|x [|y hd]];try discriminate H;price_branches H.
Qed.
End lin3e683_rank.

Module lin3e758_cash.
Import Individual62 lin3e107_cfold lin3e683_rank lin3e82_word lin3e111_conv lin3e213_train lin3e216_room lin3e618_counter lin3e93_sweep.
Local Opaque p4.
Definition valid (s:sst) := exists W G,Rep s W G.
Definition cash s := p4 (rank s).
Definition delta (s:sst) := snd s.
Definition expense s n t := (Z.of_nat n+delta t-delta s<=8192*(cash t-cash s))%Z.
Lemma stay_valid s o n t : valid s -> StepOKC s o n t -> valid t.
Proof.
 intros (W & G & H) S0. destruct (S0 W G H 0inf 0 0inf) as (Y & F & a & D & _).
 exists Y,F. exact D.
Qed.
Lemma cash_pos s : (0<cash s)%Z.
Proof. apply p4_pos. Qed.
Lemma cash_gain s t : rank s<rank t -> (4*cash s<=cash t)%Z.
Proof. unfold cash. rewrite <-fourS. apply compare_p4. Qed.
Lemma head_cap hd : hok hd=true -> (hv hd<=1)%Z.
Proof.
 destruct hd as [|h [|j tl]];cbn [hok hv];try discriminate;try lia.
 rewrite Nat.leb_le. lia.
Qed.
Lemma valid_bound k hd q I :
 valid (k,hd,q,I) ->
 (I<=4*p4 q /\ (-4<=lval hd q I -> -11*p4 q<=I))%Z.
Proof.
 intros (W & G & H). pose proof H as (_ & _ & Ok & _).
 assert (U:(I<=p4 (S q))%Z).
 { exact (counter_bound _ _ _ 0 (fun x=>x) 0 k hd q I H
   ltac:(intros Y F R l a r;exists Y,F,a;rewrite Nat.add_0_r;split;[exact R|];split;[constructor|reflexivity])). }
 rewrite fourS in U. split;[exact U|].
 unfold lval. destruct (bres_spec I) as (d & _ & D). rewrite fourS.
 pose proof (p4_pos q). pose proof (Z.mul_le_mono_nonneg_r _ _ (4*p4 q) ltac:(lia) (head_cap _ Ok)).
 lia.
Qed.
End lin3e758_cash.

Module lin3e758_atom.
Import Individual62 lin3e126_foldz lin3e683_rank lin3e111_conv lin3e213_train lin3e216_room lin3e758_cash lin3e93_sweep.
Local Opaque p4 lval.
Definition atom (s:sst) (g:N) (t:sst) :=
 (-11*cash s<=delta s /\ Z.of_N g+delta t<=512*cash s)%Z.
Lemma rank_base k hd q I : (p4 q<=cash (k,hd,q,I))%Z.
Proof. apply compare_p4. unfold rank. lia. Qed.
Lemma atom_intro k hd q I g t :
 (-11*p4 q<=I /\ Z.of_N g+delta t<=512*p4 q)%Z ->
 atom (k,hd,q,I) g t.
Proof. pose proof (rank_base k hd q I). unfold atom. cbn [delta snd]. lia. Qed.
Ltac atom_cases H :=
 repeat (match type of H with
 | (if ?c then _ else _)=_ => destruct c eqn:?
 | (match ?c with _ => _ end)=_ => destruct c eqn:? end;try discriminate H);
 apply Some_inj in H;rewrite <- H;bools;cbv beta iota delta [delta snd];rewrite ?fourS;lia.
Lemma marker_atom s g t : valid s -> vmk s g=Some t -> atom s g t.
Proof.
 destruct s as [[[k hd] q] I]. intros A H.
 apply atom_intro. destruct (valid_bound _ _ _ _ A) as [U L].
 destruct A as (W & G & _ & _ & Ok & _). pose proof (p4_pos q).
 unfold vmk in H. cbv zeta in H.
 destruct hd as [|x [|y hd]];try discriminate Ok;destruct k;atom_cases H.
Qed.
Lemma end_atom s o g t : valid s -> vend s o g=Some t -> atom s g t.
Proof.
 destruct s as [[[k hd] q] I]. intros A H.
 apply atom_intro. destruct (valid_bound _ _ _ _ A) as [U L].
 destruct A as (W & G & _ & _ & Ok & _). pose proof (p4_pos q).
 unfold vend in H. cbv zeta in H.
 destruct hd as [|x [|y hd]];try discriminate Ok;destruct k,o;atom_cases H.
Qed.
Lemma endV_atom s g t : valid s -> vendV s g=Some t -> atom s g t.
Proof.
 destruct s as [[[k hd] q] I]. intros A H.
 apply atom_intro. destruct (valid_bound _ _ _ _ A) as [U L].
 destruct A as (W & G & _ & _ & Ok & _). pose proof (p4_pos q).
 unfold vendV in H. cbv zeta in H.
 destruct hd as [|x [|y hd]];try discriminate Ok;destruct k;try discriminate H;atom_cases H.
Qed.
End lin3e758_atom.
