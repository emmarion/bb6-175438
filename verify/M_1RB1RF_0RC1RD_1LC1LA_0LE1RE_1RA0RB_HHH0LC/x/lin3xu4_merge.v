From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3d28_dd lin3d40_bridge lin3e0_fastphi lin3e17_law lin3e17_ret lin3e20_asc lin3e20_zone lin3e212_merge lin3e213_pair lin3e213_train lin3e216_room lin3e221_blocks lin3e223_place lin3e223_token lin3e35_cst lin3e35_hcr lin3e35_kap lin3e35_wok lin3e37_lean lin3e38_sz lin3e39_sz lin3e448_cross lin3e525_tick lin3e701_range lin3e772_index lin3e774_clock lin3e774_residue lin3e774_switch lin3e775_base lin3e775_bill lin3e775_budget lin3e775_drop lin3e775_seed lin3e775_walk lin3e83_law lin3e92_inv lin3e93_sweep lin3e9_inv lin3e9_unit lin3f14_gap lin3m2_ahalf lin3r_round lin3r_rules lin3s7_blk lin3v04_base lin3v04_land lin3v04_res lin3v04_short.
From L3 Require lin3e16_turn lin3r13_psi lin3e775_clock lin3e775_child lin3e775_finish lin3e775_fit lin3e775_room lin3e775_short lin3e775_contact lin3e707_token lin3e103_asc lin3v08_short lin3v04_res lin3v04_short.
From L3 Require Import lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_ret lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok lin3e212_merge lin3e213_pair lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3e775_base lin3e775_drop lin3e775_bill lin3e775_walk lin3e775_budget lin3e17_ret lin3d40_bridge lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst lin3e83_law lin3v04_base lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation reserve := lin3e775_drop.reserve.
Local Notation ChSz := lin3e39_sz.ChSz.
From L3 Require Import lin3e775_clock lin3e775_finish.
Local Notation marginSize := lin3e774_residue.marginSize.
From L3 Require Import lin3xh4_merge lin3xt9_core lin3xu4_visit.
(* lin3xu4_merge: LIFT of lin3xu4_visit.visitE to the merge at pair two: one theorem for 352 X < 15 A <= 472 X (X = 4^PK, A = the merge's deficit); the text after the visit is lin3xh4_merge.base_shortD's.
   merge_slot, merge_seeds: the merge's register meets lin3xt9_core.ddSlot with e = 4, and its three seeds have the goodE form.  No margin, no level. *)
Lemma merge_h ka : (3<=ka)%nat -> (2<=hK ka /\ 4*hK ka+10<=PK ka)%nat.
Proof. intro K. pose proof (h_bd ka K). pose proof (P_l ka K) as L. unfold lK in L. pose proof (LpN_lin (ka-1)). lia. Qed.
Lemma merge_slot ka i t : (3<=ka)%nat -> arrival_data ka i t -> let P:=PK ka in let x:=remT ka i (2+t) in ddSlot P x 4 (exS P (Z.to_N x)) (exN P (Z.to_N x)).
Proof. intros K D. split;[lia|exact (base_contact ka i t K D)]. Qed.
Lemma merge_seeds ka x : (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> seedsE (PK ka) (hK ka) x.
Proof. intros K R. exact (conj (base_seed ka x 24 K R) (conj (base_seed ka x 28 K R) (base_seed ka x 32 K R))). Qed.
Lemma word_numbers X a p0 Y XX aa aT Pz qz K L x T E qk v sc tk W :
 1000000<=X -> 3*L=4*X-1 -> 0<=Pz -> 12*Pz+4<=4*X -> K=24*L-9*Pz-4 -> 0<=x -> 15*(12*Pz+16+4*x)<=472*X ->
 1000000*X<=XX -> 4096*XX<=Y -> 0<a<=X -> 1<=p0<=a -> a<=aa -> a<= -aT -> T<= -1 -> -T<=8*X ->
 15*E= -(480*aT)+256*aa-76 -> 0<=qk<=8*X -> sc=E+6*Pz+12 -> sc<=256*XX+18*Pz+40 ->
 tk=E+qk-T-2*qz+10+2*(2*Pz+3) -> 0<=qz<=2*Pz -> K-3*x+6<=v<=K-3*x+6+3*X -> 2*Y<=W ->
 0<=sc /\ 4100<=W /\ sc<=W-4 /\ 6*L+2<=v /\ v<=64*X /\ p0+2<=tk<=64*Y+2 /\ Y<=W-4-sc.
Proof. intros. repeat split;lia. Qed.
Theorem base_mergeW ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 352*4^Z.of_nat (PK ka)<15*deficit ka i (2+t)<=472*4^Z.of_nat (PK ka) ->
 lin3xh4_merge.shortMergeD ka i t.
Proof.
 intros K V Data [Lo Hi] l w R0 W.
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 pose proof Data as Data0. destruct Data as (Y0 & S1 & U & D).
 pose proof (regP ka K) as R.
 pose proof (lin3e39_sz.chP ka K) as Ch.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *. set (h:=hK ka) in *.
 set (a:=exS P (Z.to_N x)) in *. set (b:=exN P (Z.to_N x)) in *.
 set (G:=(sixGap P-4)%N) in *.
 change (352*scale P<15*chargeAt P x) in Lo. change (15*chargeAt P x<=472*scale P) in Hi.
 pose proof (scale_pos P) as Xp. pose proof (proj1 R) as Big.
 pose proof (n_A P R) as NA. pose proof (A_big P R) as AB. pose proof (L_A P R) as LA. fold (scale P) in NA,AB,LA.
 pose proof (visitE P h x a b 4 R (proj1 (merge_h ka K)) (proj2 (merge_h ka K)) (merge_seeds ka x K Mod) (merge_slot ka i t K Data0) (conj Lo Hi)) as F.
 unfold lin3e775_law.priceSeek in F.
 assert (T4:lowStart P x mod 4=0).
 { unfold lowStart,chargeAt.
   replace (24*scale P-(12*Z.of_nat P+16+4*x)) with ((6*scale P-3*Z.of_nat P-4-x)*4) by lia.
   apply Z.mod_mul. lia. }
 pose proof (seek_size P (lowStart P x) (KR P-3*x+6) ltac:(unfold lowStart;lia) T4) as SS.
 destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n T] v]. destruct F as [Stop Sh]. destruct SS as (TM & Vb).
 pose proof Stop as (Ln & Lt & Clk & Neg & Bd & V6 & Res & A). unfold marginSize in Neg.
 set (q:=(P+(P-n))%nat) in *.
 assert (QN:(q+n=2*P)%nat) by (unfold q;lia).
 specialize (TM ltac:(lia)).
 unfold lin3e775_child.shorter in Sh. cbv zeta in Sh. fold q in Sh. destruct Sh as (ii & m & Cost & Path).
 pose proof (small_cost P q n T ii m QN Cost) as Small.
 pose proof (even_value P q n T QN ltac:(lia)) as EV. pose proof (even_mod q n T) as SE4.
 pose proof (cost_form ka q n T Ch QN) as SCF. fold P in SCF.
 pose proof (token_mod P q n T QN ltac:(lia) TM) as TkR.
 assert (Up:4096*(scale P*scale P)<=p4 (upperP ka)).
 { pose proof (compare_p4 (S (S (sizeM ka))) (upperP ka)
     ltac:(rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia)) as L2.
   rewrite !fourS in L2. rewrite (p4_eq (sizeM ka)) in L2. unfold sizeM,PEof in L2. fold P in L2.
   replace (Z.of_nat (2*P+4)) with (Z.of_nat P+Z.of_nat P+4) in L2 by lia.
   rewrite !Z.pow_add_r in L2 by lia. change (4^4) with 256 in L2. fold (scale P) in L2. lia. }
 assert (XX:1000000*scale P<=scale P*scale P) by exact (square_big _ AB).
 pose proof (scale_pos n) as N0.
 assert (SN:scale n<=scale P) by (unfold scale;apply Z.pow_le_mono_r;lia).
 assert (P0e:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (P0n:p4 (P0K ka)<=scale n) by (rewrite p4_eq;unfold scale;apply Z.pow_le_mono_r;lia).
 assert (P1:1<=p4 (P0K ka)) by (rewrite p4_eq;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia));lia).
 pose proof (prod_neg (scale n) T N0 ltac:(clear - Neg;lia)) as AT.
 pose proof (square_self (scale n) ltac:(clear - N0;lia)) as AA.
 assert (T8:-T<=8*scale P).
 { destruct (Nat.eq_dec (P-n) 0) as [Z|Z].
   - destruct Clk as (_ & _ & Ct). rewrite Z in Ct. change (T=lowStart P x) in Ct. unfold lowStart in Ct. clear - Ct Hi Xp. lia.
   - specialize (Bd Z). rewrite scaleS in Bd. lia. }
 pose proof (qK_closed (n-1)) as Eq. replace (S (S (n-1))) with (S n) in Eq by (clear - Ln;lia). fold (scale (S n)) in Eq. rewrite scaleS in Eq.
 pose proof (KR_R P R) as EK.
 set (sc:=shortCost q n T) in *. set (tk:=shortToken q n T) in *.
 assert (Etk:tk=shortE q n T+Z.of_N (qK (n-1))-T-2*Z.of_nat q+10+2*(2*Z.of_nat P+3)).
 { transitivity (shortE q n T+Z.of_N (qK (n-1))-T-2*Z.of_nat q+10+2*Z.of_nat (q+n+3));[reflexivity|]. clear - QN. lia. }
 assert (Qk:0<=Z.of_N (qK (n-1))<=8*scale P) by (clear - Eq SN N0;lia).
 assert (Hs:sc<=256*(scale P*scale P)+18*Z.of_nat P+40) by (rewrite Z.mul_assoc;exact Small).
 destruct (word_numbers (scale P) (scale n) (p4 (P0K ka)) (p4 (upperP ka)) (scale P*scale P) (scale n*scale n) (scale n*T) (Z.of_nat P) (Z.of_nat q)
   (KR P) (Z.of_N (LpN P)) x T (shortE q n T) (Z.of_N (qK (n-1))) v sc tk (Z.of_nat w) AB LA (Nat2Z.is_nonneg P) NA EK Y0 Hi XX Up (conj N0 SN) (conj P1 P0n) AA AT
   ltac:(clear - Neg;lia) T8 EV Qk SCF Hs Etk ltac:(clear - QN;lia) Vb W) as (Sc0 & W41 & ScW & Vlo & Vhi & Tkb & RestLo).
 pose proof (lin3f14_gap.scale_four ka K) as M4.
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.mod_divide in M4;[|lia]. destruct M4 as [z E]. exists (Z.of_nat z). unfold P. lia. }
 assert (Sc4:sc mod 4=0).
 { destruct Md as [z Md]. rewrite SCF. clear - Md SE4.
   pose proof (Z.div_mod (shortE q n T) 4 ltac:(lia)) as D4. rewrite SE4 in D4.
   replace (shortE q n T+6*Z.of_nat P+12) with ((shortE q n T/4+6*z+3)*4) by lia.
   apply Z.mod_mul. lia. }
 set (g:=N.of_nat w).
 assert (Hg:(4100<=g)%N) by (unfold g;clear - W41;lia).
 assert (Room:sc<=Z.of_N g-4) by (unfold g;rewrite nat_N_Z;exact ScW).
 destruct (short_walk q n T v ii m g (blocks ka i t) l R0 Cost Hg V6 Room) as [Tok5 Walk0].
 fold tk in Tok5,Walk0. fold sc in Walk0.
 exists (Z.to_N v),(Z.to_N tk-2)%N,sc.
 exists (sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-sc))::R0).
 assert (Ev:Z.of_N (Z.to_N v)=v) by (apply Z2N.id;clear - V6;lia).
 assert (Et:Z.of_N (Z.to_N tk-2)=tk-2) by (clear - Tkb P1;lia).
 split;[rewrite lin3e0_fastphi.LpF_eq;clear - Vlo V6;lia|].
 split;[rewrite p4_eq,Ev;exact Vhi|].
 rewrite Et. split;[clear - Tkb;lia|]. split.
 { pose proof (Z.div_mod tk 4 ltac:(lia)) as D4. rewrite TkR in D4. clear - D4.
   replace (tk-2) with ((tk/4)*4) by lia. apply Z.mod_mul. lia. }
 split;[exact Sc4|]. split;[exact (conj Sc0 Hs)|]. split;[exact RestLo|]. split;[exact Up|].
 split.
 { rewrite sRuns_den,den_cons1. replace (2*P+3)%nat with (q+n+3)%nat by (clear - QN;lia).
   unfold g. rewrite nat_N_Z,Z_N_nat. reflexivity. }
 unfold before_merge. fold P x a b.
 specialize (Path g (ls l (btoks (blocks ka i t))) (den R0 0inf) Hg).
 rewrite lin3e103_asc.Walk_ls.
 replace (Z.to_N tk-2+2)%N with (Z.to_N tk) by (clear - Tkb P1;lia).
 refine (progress_trans _ _ _ _ _ Walk0).
 unfold pos in Path. unfold Arr,trainS.
 unfold G,sixGap in Path. rewrite lin3e0_fastphi.LpF_eq in Path. exact Path.
Qed.
