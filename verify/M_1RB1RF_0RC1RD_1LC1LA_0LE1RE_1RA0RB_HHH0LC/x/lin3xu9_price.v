(* lin3xu9_price: WHAT STANDS BEHIND THE CASCADE, for any register size and any number j of drops.
   cost_sum   : the bill of the shorter child plus the room its frozen word needs is E + 8 L + 8: a multiple of 4 whatever the word's size is (the digit sums cancel).
   drops_price: so the word is payable at every size (lin3xu9_walk.wordPriceP), from the total gap alone.
   gap_range  : the gap in front of the word is that of the undropped price (lin3xu2_core.token_strip) and lies in the walk's range.
   drop_walk  : from the short child to a Walk with j + 1 markers;  marker_trail: these markers read as a trail (first one = the head).
   Numbers and tape: no level residue, no old base. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3xt9_core lin3exk_contact lin3e775_law lin3e525_tick lin3e767_cross.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e17_law lin3e17_val lin3e20_zone lin3e20_asc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e38_sz lin3e772_index lin3e774_residue lin3e774_clock lin3e774_land lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_finish lin3e775_walk lin3xu2_seed lin3xu2_seek lin3xu2_fall.
From L3 Require Import lin3e777_clock lin3xu2_fall lin3xu2_core lin3xu9_res.
From L3 Require Import lin3e774_switch lin3e28_merge lin3e35_cst lin3e17_abs lin3e15_psi lin3e775_short lin3e774_tail.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.

From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val.
From L3 Require Import lin3e774_switch lin3e35_hcr lin3e35_kap lin3e35_cst lin3e774_residue lin3e774_clock lin3e774_land lin3e775_drop lin3e775_base lin3e775_mark lin3e775_clock lin3e777_clock lin3xu2_seed.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3d27_death.
From L3 Require Import lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek.
Local Open Scope Z_scope.
From L3 Require lin3e98_real lin3e19_step lin3xu9_walk lin3e707_token lin3e51_wakef lin3e105_skel lin3e98_frz0.
From L3 Require Import lin3xu9_mark lin3e213_pair lin3e223_place lin3e35_kap.
From L3 Require lin3xh4_merge lin3r19_jump.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation p4_eq := lin3e93_sweep.p4_eq.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bnE := lin3v07_zero.bnE.
Lemma cells_two p : (2<=p)%nat -> Z.of_nat (lin3e51_wakef.fzcl p)=11+6*Z.of_nat p+Z.of_N (kapG 2 p) /\ Z.of_N (kapG 1 (S p))=1+Z.of_N (kapG 2 p) /\ 0<=Z.of_N (kapG 2 p)<=3*Z.of_nat p.
Proof.
 intro H. pose proof (LpN_ge5 p ltac:(lia)) as L5.
 split;[|split].
 - rewrite lin3e51_wakef.fzcl_eq. pose proof (lin3e98_real.fz_cells p ltac:(pose proof (LpN_eq p);lia)) as F. lia.
 - pose proof (kapG_split p 1 1 ltac:(lia) ltac:(lia)) as K. change (1+p)%nat with (S p) in K. change (cellsW (blkN p (LpN p-(1+N.of_nat 1))))%N with (kapG 2 p) in K. lia.
 - pose proof (kapG_le 2 p). lia.
Qed.
Lemma cost_sum q n T : let p:=(q+n+2)%nat in (1<=q+n)%nat ->
 (N.of_nat (lin3e51_wakef.fzcl p)<=?8*lin3e0_fastphi.LpF (p-1)+4*N.of_nat p+12)%N=true /\
 shortE q n T<=shortCost q n T<=shortE q n T+5*Z.of_nat p+7 /\
 shortCost q n T+Z.of_N (bneedG p)=shortE q n T+8*Z.of_N (LpN (p-1))+8 /\
 shortCost q n T+Z.of_N (bnE p)=shortE q n T+8*Z.of_N (LpN p)+8.
Proof.
 intros p H. destruct (cells_two p ltac:(unfold p;lia)) as (F & K1 & K2).
 pose proof (LpN_lin (p-1)) as L1. pose proof (LpN_ge5 (p-1) ltac:(unfold p;lia)) as L5.
 assert (L2:(LpN p=4*LpN (p-1)+1)%N) by (replace p with (S (p-1)) at 1 by (unfold p;lia);rewrite LpN_S;lia).
 assert (C:(N.of_nat (lin3e51_wakef.fzcl p)<=8*lin3e0_fastphi.LpF (p-1)+4*N.of_nat p+12)%N) by (rewrite lin3e0_fastphi.LpF_eq;lia).
 assert (S0:shortCost q n T=shortE q n T+2*Z.of_nat p+7+Z.of_N (kapG 2 p)).
 { unfold shortCost. cbv zeta. replace (q+n+3)%nat with (S p) by (unfold p;lia). rewrite psiE_gen. pose proof (cOv_gen p). lia. }
 split;[apply N.leb_le;exact C|]. split;[lia|]. split.
 - rewrite S0. unfold bneedG. rewrite lin3e0_fastphi.LpF_eq in *. lia.
 - rewrite S0. unfold bnE. pose proof (lin3e98_frz0.frz_room0 p) as Fr. rewrite <-lin3e51_wakef.fzcl_eq in Fr. rewrite LpN_eq in *. lia.
Qed.
Lemma cost_pos q n T i m : bill q n T true (T+scale (S q)) i m -> 0<=shortCost q n T.
Proof.
 intros (I & C & F). set (P:=(q+n+3)%nat) in *. fold (shortE q n T) in C,F.
 pose proof (lin3r19_jump.used_psi (FE P tE) i i (or_introl eq_refl) ltac:(change (maxSN (FE P tE)) with (LpN P-1)%N;lia) ltac:(lia)) as U. rewrite N.sub_diag in U.
 assert (E:shortCost q n T=Z.of_N (usedFN (FE P tE) i i)+Z.of_nat (cOv P)) by (unfold shortCost;fold P;lia). lia.
Qed.
Lemma even_mod4 q n T : shortE q n T mod 4=0.
Proof.
 unfold shortE,evenValue. change (hdd true) with O. set (s:=scale (q+n-2)). set (v:=afterValue n (T+scale (S q))).
 replace (2048*s*(Z.of_nat 0+1)+12-32*v) with ((512*s+3-8*v)*4) by lia. apply Z.mod_mul. lia.
Qed.
Lemma scale_p4 n : p4 n=scale n. Proof. exact (p4_eq n). Qed.
Theorem drops_price ka q n T i m w : let p:=(q+n+2)%nat in let Y:=p4 (upperP ka) in
 (1<=q+n<=2*PK ka)%nat -> bill q n T true (T+scale (S q)) i m -> 4096*(scale (PK ka)*scale (PK ka))<=Y -> Z.of_nat (PK ka)<=scale (PK ka) -> 1000000<=scale (PK ka) ->
 2*Y<=Z.of_nat w<=40*Y -> Z.of_nat w mod 4=3 ->
 0<=shortCost q n T<=Z.of_nat w-4 /\ lin3xu9_walk.wordPriceP ka p (Z.to_nat (Z.of_nat w-4-shortCost q n T)).
Proof.
 intros p Y Qn Bi Up PX XB W W4. set (X:=scale (PK ka)) in *.
 pose proof (cost_pos _ _ _ _ _ Bi) as S0. pose proof (short_cost (PK ka) q n T i m ltac:(lia) Bi) as S1. fold X in S1. rewrite <-Z.mul_assoc in S1.
 destruct (cost_sum q n T ltac:(lia)) as (C0 & Ce & C1 & C2). fold p in C0,Ce,C1,C2.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (even_mod4 q n T) as Em.
 assert (Lb:Z.of_N (LpN (p-1))<=22*(X*X) /\ Z.of_N (LpN p)<=22*(X*X)).
 { pose proof (LpN_Z (p-1)) as A. pose proof (LpN_Z p) as B. fold (scale (S (p-1))) in A. fold (scale (S p)) in B.
   pose proof (scale_mono (S (p-1)) (3+(PK ka+PK ka)) ltac:(unfold p;lia)) as A1. pose proof (scale_mono (S p) (3+(PK ka+PK ka)) ltac:(unfold p;lia)) as B1.
   rewrite !scale_add in A1,B1. change (scale 3) with 64 in A1,B1. fold X in A1,B1. lia. }
 set (sc:=shortCost q n T) in *. set (E:=shortE q n T) in *.
 split;[lia|]. set (rest:=Z.to_nat (Z.of_nat w-4-sc)).
 assert (Er:Z.of_nat rest=Z.of_nat w-4-sc) by (unfold rest;lia).
 assert (E1:Z.of_N (N.of_nat rest-bneedG p)=Z.of_nat w-12-E-8*Z.of_N (LpN (p-1))) by lia.
 assert (E2:Z.of_N (N.of_nat rest-bnE p)=Z.of_nat w-12-E-8*Z.of_N (LpN p)) by lia.
 assert (Md:forall L,(Z.of_nat w-12-E-8*L) mod 4=3).
 { intro L. pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(lia)) as D. rewrite W4 in D. pose proof (Z.div_mod E 4 ltac:(lia)) as D2. rewrite Em in D2.
   replace (Z.of_nat w-12-E-8*L) with (3+(Z.of_nat w/4-3-E/4-2*L)*4) by lia. rewrite Z.mod_add by lia. reflexivity. }
 unfold lin3xu9_walk.wordPriceP. fold Y. split.
 { unfold lin3e126_foldz.bchkG. rewrite C0. rewrite (proj2 (Nat.leb_le 3 p)) by (unfold p;lia). rewrite (proj2 (N.leb_le _ _)) by lia. reflexivity. }
 split;[rewrite E1;lia|]. split;[apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod,E1;exact (Md _)|].
 split;[lia|]. split;[rewrite E2;lia|]. apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod,E2;exact (Md _).
Qed.
Lemma tk_numbers X a p0 Y XX aa aT Pz qz T E qk tk :
 1000000<=X -> 0<=Pz<=X -> 1000000*X<=XX -> 4096*XX<=Y -> 0<a<=X -> 1<=p0<=a -> a<=aa<=XX -> a<= -aT -> -aT<=8*XX -> T<= -1 -> -T<=8*X ->
 15*E= -(480*aT)+256*aa-76 -> 0<=qk<=8*X -> tk=E+qk-T-2*qz+10+2*(2*Pz+3) -> 0<=qz<=2*Pz ->
 p0+2<=tk<=64*Y+2.
Proof. intros. split;lia. Qed.
Theorem gap_range ka j q n T : let P:=PK ka in let tk:=shortToken q n T in
 (j<=P)%nat -> q=(P-j+(P-n))%nat -> (1<=n<=P)%nat -> (P<=2*n+3)%nat -> T<=-1 -> -T<=8*scale P -> T mod 4=0 ->
 4096*(scale P*scale P)<=p4 (upperP ka) -> Z.of_nat P<=scale P -> 1000000<=scale P ->
 p4 (P0K ka)+2<=tk<=64*p4 (upperP ka)+2 /\ tk mod 4=2.
Proof.
 intros P tk J Q N Nl T0 T8 Tm Up PX XB. set (X:=scale P) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 unfold tk. rewrite Q,(token_strip P n T j ltac:(lia) J ltac:(lia)). set (q1:=(P+(P-n))%nat).
 assert (J1:(q1+n=2*P)%nat) by (unfold q1;lia).
 pose proof (lin3xh4_merge.even_value P q1 n T J1 ltac:(lia)) as EV.
 pose proof (lin3xh4_merge.token_mod P q1 n T J1 ltac:(lia) Tm) as Tk. split;[|exact Tk].
 pose proof (scale_pos n) as N0. pose proof (scale_mono n P ltac:(lia)) as Nx. fold X in Nx.
 pose proof (qK_closed (n-1)) as Eq. replace (S (S (n-1))) with (S n) in Eq by lia. fold (scale (S n)) in Eq. rewrite scaleS in Eq.
 pose proof (scale_mono (P0K ka) n ltac:(lia)) as P0n. rewrite <-scale_p4 in P0n. pose proof (scale_pos (P0K ka)) as P1. rewrite <-scale_p4 in P1.
 assert (AA:scale n<=scale n*scale n<=X*X) by (split;[rewrite <-(Z.mul_1_r (scale n)) at 1;apply Z.mul_le_mono_nonneg_l;lia|apply Z.mul_le_mono_nonneg;lia]).
 assert (AT:scale n<= -(scale n*T)) by (rewrite <-Z.mul_opp_r;rewrite <-(Z.mul_1_r (scale n)) at 1;apply Z.mul_le_mono_nonneg_l;lia).
 assert (AU: -(scale n*T)<=8*(X*X)) by (rewrite <-Z.mul_opp_r;replace (8*(X*X)) with (X*(8*X)) by ring;apply Z.mul_le_mono_nonneg;lia).
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P01:1<=p4 (P0K ka)<=scale n) by (split;[lia|exact P0n]).
 refine (tk_numbers X (scale n) (p4 (P0K ka)) (p4 (upperP ka)) (X*X) (scale n*scale n) (scale n*T) (Z.of_nat P) (Z.of_nat q1) T (shortE q1 n T) (Z.of_N (qK (n-1))) _
   XB (conj (Nat2Z.is_nonneg P) PX) XX Up (conj N0 Nx) P01 AA AT AU T0 T8 EV _ _ _).
 - clear -Eq Nx N0. lia.
 - unfold shortToken. clear -J1. lia.
 - clear -J1. lia.
Qed.
Theorem drop_walk ka start j ws q n T v w (R:list run) : let P:=PK ka in let Y:=p4 (upperP ka) in
 (j<=P)%nat -> q=(P-j+(P-n))%nat -> (1<=n<=P)%nat -> (P<=2*n+3)%nat -> T<=-1 -> -T<=8*scale P -> T mod 4=0 -> 6<=v ->
 4096*(scale P*scale P)<=Y -> Z.of_nat P<=scale P -> 1000000<=scale P -> 2*Y<=Z.of_nat w<=40*Y -> Z.of_nat w mod 4=3 ->
 childOf start ws q n T v ->
 exists g p rest Rt,(p+j=2*P+2)%nat /\ p4 (P0K ka)<=Z.of_N g<=64*Y /\ lin3e105_skel.rN g=O /\
  den Rt 0inf=WOv (S p) *> [S0]^^rest *> den R 0inf /\ lin3xu9_walk.wordPriceP ka p rest /\
  forall l,start l (Dd *> [S0]^^w *> den R 0inf) -[tm]->+ Walk l (Z.to_N v::leftOf ws) (g+2)%N Rt.
Proof.
 intros P Y J Q N Nl T0 T8 Tm V6 Up PX XB W W4 (i & m & Bi & Run).
 destruct (gap_range ka j q n T J Q N Nl T0 T8 Tm Up PX XB) as (G & G4).
 destruct (drops_price ka q n T i m w ltac:(fold P;lia) Bi Up PX XB W W4) as (Sc0 & Wp).
 assert (Y1:1000000<=Y) by nia.
 set (tk:=shortToken q n T) in *. set (sc:=shortCost q n T) in *.
 exists (Z.to_N (tk-2)),(q+n+2)%nat,(Z.to_nat (Z.of_nat w-4-sc)),(sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_nat w-4-sc))::R).
 pose proof (p4_eq (P0K ka)) as P1. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia)) as P2.
 split;[fold P;lia|]. split;[rewrite Z2N.id;[fold Y in G;lia|lia]|]. split.
 { apply Nat2Z.inj. unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4.
   pose proof (Z.div_mod tk 4 ltac:(lia)) as D. rewrite G4 in D. replace (tk-2) with (tk/4*4) by lia. apply Z.mod_mul. lia. }
 split.
 { rewrite sRuns_den,lin3d40_bridge.den_cons1. replace (S (q+n+2)) with (q+n+3)%nat by lia. rewrite Z_N_nat. reflexivity. }
 split;[exact Wp|]. intro l.
 destruct (short_walk q n T v i m (N.of_nat w) (leftOf ws) l R Bi ltac:(lia) V6 ltac:(rewrite nat_N_Z;exact (proj2 Sc0))) as [_ Sw].
 specialize (Run (N.of_nat w) l (den R 0inf) ltac:(lia)). rewrite Nat2N.id in Run.
 refine (progress_trans _ _ _ _ Run _). fold tk sc in Sw. rewrite nat_N_Z in Sw.
 replace (Z.to_N (tk-2)+2)%N with (Z.to_N tk) by lia. exact Sw.
Qed.
Theorem marker_trail ka lo ws v g Rt : 6<=v -> Forall (fun m=>6<=m) ws ->
 (Forall (fun m=>lo+2<=m<=64*p4 (PK ka)) (ws++[v])) -> p4 (P0K ka)<=lo ->
 exists hd vs,(hd=Z.to_N (List.hd v ws-2)) /\ length vs=length ws /\ Forall (lin3e707_token.broad ka) (hd::vs) /\
 lin3e9_ret.gapsR (Z.to_N v::leftOf ws) ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf.
Proof.
 intros V6 W6 B Lo.
 assert (E:exists X0 Xs,ws++[v]=X0::Xs /\ X0=List.hd v ws /\ length Xs=length ws).
 { destruct ws as [|x ws];[exists v,(@nil Z);split;[reflexivity|];split;reflexivity|]. exists x,(ws++[v]). split;[reflexivity|]. split;[reflexivity|]. rewrite length_app. cbn [length]. lia. }
 destruct E as (X0 & Xs & E & H0 & Ln).
 assert (B6:Forall (fun m=>6<=m) (ws++[v])) by (apply Forall_app;split;[exact W6|constructor;[exact V6|constructor]]).
 rewrite E in B,B6.
 exists (Z.to_N (X0-2)),(map (fun x=>Z.to_N (x-2)) Xs). split;[rewrite H0;reflexivity|]. split;[rewrite length_map;exact Ln|]. split.
 { change (Z.to_N (X0-2)::map (fun x=>Z.to_N (x-2)) Xs) with (map (fun x=>Z.to_N (x-2)) (X0::Xs)). apply Forall_map.
   revert B B6. generalize (X0::Xs). intros L B B6. rewrite Forall_forall in *. intros x I. specialize (B x I). specialize (B6 x I). cbv beta in *.
   unfold lin3e707_token.broad. rewrite Z2N.id by lia. lia. }
 assert (Er:Z.to_N v::leftOf ws=rev (map Z.to_N (X0::Xs))) by (rewrite <-E,map_app,rev_app_distr;reflexivity).
 assert (X6:6<=X0) by (inversion B6;assumption).
 assert (Em:map (fun x=>(Z.to_N x-2)%N) Xs=map (fun x=>Z.to_N (x-2)) Xs).
 { inversion B6 as [|? ? _ B7];subst. apply map_ext_in. intros x I. rewrite Forall_forall in B7. specialize (B7 x I). cbv beta in B7. lia. }
 rewrite Er. cbn [map]. rewrite lin3e9_ret.gapsR_trail,trailRuns_den,trailR_app,trailR_one,map_map,Em.
 replace (Z.to_N X0-2)%N with (Z.to_N (X0-2)) by lia. reflexivity.
Qed.
