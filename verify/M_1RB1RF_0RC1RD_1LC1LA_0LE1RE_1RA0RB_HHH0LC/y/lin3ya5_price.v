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
From L3 Require Import lin3xv3_num lin3xv3_price lin3xu9_price.
From L3 Require Import lin3xu2_core lin3e17_law lin3e775_law.
Local Notation p4_eq := lin3e93_sweep.p4_eq.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
Local Notation bnE := lin3v07_zero.bnE.
(* lin3ya5_price: THE SHORTER CHILD'S WORD PAID FROM ONE SIDE, for any gap w behind the merge.  X = 4^PK.
   The register reads the frozen word from K1 (b = true, need bneedG) or from KE (b = false, need bnE, four times as much), never both; lin3xu9_walk.wordPriceP and lin3xv3_num.wordPriceR ask for both.
   billB      : the exact bill of side b:  E + 8 L + 12 + 4^P0K <= w.
   payB_of_bill, drop_walkB : that bill is all the walk needs (lin3xu9_price.drops_price / drop_walk and lin3xv3_price's laws are the cases with a large w).
   Numbers and tape: no register, no old base. *)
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
 pose proof (p4_eq (P0K ka)) as P1. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia)) as P2.
 set (sc:=shortCost q n T) in *. set (E:=shortE q n T) in *.
 assert (Md:forall L,(Z.of_nat w-12-E-8*L) mod 4=3).
 { intro L. pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(lia)) as D. rewrite W4 in D. pose proof (Z.div_mod E 4 ltac:(lia)) as D2. rewrite Em in D2.
   replace (Z.of_nat w-12-E-8*L) with (3+(Z.of_nat w/4-3-E/4-2*L)*4) by lia. rewrite Z.mod_add by lia. reflexivity. }
 set (rest:=Z.to_nat (Z.of_nat w-4-sc)). unfold wordPriceB. destruct b.
 - assert (Er:Z.of_nat rest=Z.of_nat w-4-sc) by (unfold rest;lia).
   assert (E1:Z.of_N (N.of_nat rest-bneedG p)=Z.of_nat w-12-E-8*Z.of_N (LpN (p-1))) by lia.
   split;[lia|]. split.
   { unfold lin3e126_foldz.bchkG. rewrite C0. rewrite (proj2 (Nat.leb_le 3 p)) by (unfold p;lia). rewrite (proj2 (N.leb_le _ _)) by lia. reflexivity. }
   split;[rewrite E1;lia|]. apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod,E1;exact (Md _).
 - assert (Er:Z.of_nat rest=Z.of_nat w-4-sc) by (unfold rest;lia).
   assert (E2:Z.of_N (N.of_nat rest-bnE p)=Z.of_nat w-12-E-8*Z.of_N (LpN p)) by lia.
   split;[lia|]. split;[lia|]. split;[rewrite E2;lia|]. apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod,E2;exact (Md _).
Qed.
(* from the shorter child to a walk with j + 1 markers; the hypothesis on w is the bill *)
Theorem drop_walkB ka b start j ws q n T v w (R:list run) : let P:=PK ka in let Y:=p4 (upperP ka) in
 (j<=P)%nat -> q=(P-j+(P-n))%nat -> (1<=n<=P)%nat -> (P<=2*n+3)%nat -> T<=-1 -> -T<=8*scale P -> T mod 4=0 -> 6<=v ->
 4096*(scale P*scale P)<=Y -> Z.of_nat P<=scale P -> 1000000<=scale P -> billB ka b q n T w -> (4100<=w)%nat -> Z.of_nat w<=40*Y -> Z.of_nat w mod 4=3 ->
 childOf start ws q n T v ->
 exists g p rest Rt,(p+j=2*P+2)%nat /\ p4 (P0K ka)<=Z.of_N g<=64*Y /\ lin3e105_skel.rN g=O /\
  den Rt 0inf=WOv (S p) *> [S0]^^rest *> den R 0inf /\ wordPriceB ka b p rest /\
  forall l,start l (Dd *> [S0]^^w *> den R 0inf) -[tm]->+ Walk l (Z.to_N v::leftOf ws) (g+2)%N Rt.
Proof.
 intros P Y J Q N Nl T0 T8 Tm V6 Up PX XB Bl W41 W W4 (i & m & Bi & Run).
 destruct (gap_range ka j q n T J Q N Nl T0 T8 Tm Up PX XB) as (G & G4).
 assert (Pt:(2<=P)%nat) by (unfold P,PK;lia).
 assert (Y1:1000000<=Y) by (assert (1*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia);lia).
 destruct (payB_of_bill ka b q n T i m w ltac:(lia) ltac:(lia) Bi Bl ltac:(fold Y;lia) W W4) as (Sc0 & Wp).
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
(* THE BILL IN THE TWO STRIPS, for a gap of 4096/15 X^2 cells (the fourth merge's `produced`): c = 15*chargeAt.  Side K1 pays below 460, side KE below 400; after a dropped marker both pay. *)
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
