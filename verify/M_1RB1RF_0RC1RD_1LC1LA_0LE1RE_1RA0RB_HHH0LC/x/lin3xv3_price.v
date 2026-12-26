(* lin3xv3_price (gen_drops.py after lin3xu9_price): THE BILL BEHIND THE CASCADE AT A SMALL GAP.  X = 4^PK.
   lin3xu2_fall.short_cost bounds the bill of the shorter child by 256 X^2; a stop CrossFour has only that much (`produced`, 256 X^2 .. 2048 X^2), so the word could not be paid.
   even_form : the bill exactly;  run_small : after at least one dropped marker 4^n |T| <= 2 X^2;  even_small : so the bill is at most 82 X^2.
   drops_priceR, drop_walkR : lin3xu9_price's laws from 256 X^2 cells on, the word's price in the weak form lin3xv3_num.wordPriceR.  Numbers and tape: no register, no old base. *)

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
From L3 Require Import lin3xv3_num lin3xu9_price.
From L3 Require Import lin3xu2_core lin3e17_law lin3e775_law.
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
Theorem drops_priceR ka q n T i m w : let p:=(q+n+2)%nat in let Y:=p4 (upperP ka) in
 (2<=q+n<=2*PK ka-1)%nat -> (n<=PK ka)%nat -> -(scale n*T)<=2*(scale (PK ka)*scale (PK ka)) -> bill q n T true (T+scale (S q)) i m -> 4096*(scale (PK ka)*scale (PK ka))<=Y -> Z.of_nat (PK ka)<=scale (PK ka) -> 1000000<=scale (PK ka) ->
 256*(scale (PK ka)*scale (PK ka))<=Z.of_nat w<=40*Y -> Z.of_nat w mod 4=3 ->
 0<=shortCost q n T<=Z.of_nat w-4 /\ wordPriceR ka p (Z.to_nat (Z.of_nat w-4-shortCost q n T)).
Proof.
 intros p Y Qn Nn Tn Bi Up PX XB W W4. set (X:=scale (PK ka)) in *.
 pose proof (cost_pos _ _ _ _ _ Bi) as S0. pose proof (even_small (PK ka) q n T ltac:(lia) Nn Tn) as S1. fold X in S1.
 destruct (cost_sum q n T ltac:(lia)) as (C0 & Ce & C1 & C2). fold p in C0,Ce,C1,C2.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (even_mod4 q n T) as Em.
 assert (Lb:Z.of_N (LpN (p-1))<=6*(X*X) /\ Z.of_N (LpN p)<=6*(X*X)).
 { pose proof (LpN_Z (p-1)) as A. pose proof (LpN_Z p) as B. fold (scale (S (p-1))) in A. fold (scale (S p)) in B.
   pose proof (scale_mono (S (p-1)) (2+(PK ka+PK ka)) ltac:(unfold p;lia)) as A1. pose proof (scale_mono (S p) (2+(PK ka+PK ka)) ltac:(unfold p;lia)) as B1.
   rewrite !scale_add in A1,B1. change (scale 2) with 16 in A1,B1. fold X in A1,B1. lia. }
 set (sc:=shortCost q n T) in *. set (E:=shortE q n T) in *.
 pose proof (p4_eq (P0K ka)) as P1. pose proof (scale_mono (P0K ka) (PK ka) ltac:(unfold PK;lia)) as P2. fold X in P2. unfold scale in P2 at 1. rewrite <-P1 in P2.
 split;[lia|]. set (rest:=Z.to_nat (Z.of_nat w-4-sc)).
 assert (Er:Z.of_nat rest=Z.of_nat w-4-sc) by (unfold rest;lia).
 assert (E1:Z.of_N (N.of_nat rest-bneedG p)=Z.of_nat w-12-E-8*Z.of_N (LpN (p-1))) by lia.
 assert (E2:Z.of_N (N.of_nat rest-bnE p)=Z.of_nat w-12-E-8*Z.of_N (LpN p)) by lia.
 assert (Md:forall L,(Z.of_nat w-12-E-8*L) mod 4=3).
 { intro L. pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(lia)) as D. rewrite W4 in D. pose proof (Z.div_mod E 4 ltac:(lia)) as D2. rewrite Em in D2.
   replace (Z.of_nat w-12-E-8*L) with (3+(Z.of_nat w/4-3-E/4-2*L)*4) by lia. rewrite Z.mod_add by lia. reflexivity. }
 unfold wordPriceR. fold Y. split.
 { unfold lin3e126_foldz.bchkG. rewrite C0. rewrite (proj2 (Nat.leb_le 3 p)) by (unfold p;lia). rewrite (proj2 (N.leb_le _ _)) by lia. reflexivity. }
 split;[rewrite E1;lia|]. split;[apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod,E1;exact (Md _)|].
 split;[lia|]. split;[rewrite E2;lia|]. apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod,E2;exact (Md _).
Qed.
Theorem drop_walkR ka start j ws q n T v w (R:list run) : let P:=PK ka in let Y:=p4 (upperP ka) in
 (j<=P)%nat -> q=(P-j+(P-n))%nat -> (1<=n<=P)%nat -> (P<=2*n+3)%nat -> T<=-1 -> -T<=8*scale P -> T mod 4=0 -> 6<=v ->
 4096*(scale P*scale P)<=Y -> Z.of_nat P<=scale P -> 1000000<=scale P -> -(scale n*T)<=2*(scale P*scale P) -> (1<=j)%nat -> 256*(scale P*scale P)<=Z.of_nat w<=40*Y -> Z.of_nat w mod 4=3 ->
 childOf start ws q n T v ->
 exists g p rest Rt,(p+j=2*P+2)%nat /\ p4 (P0K ka)<=Z.of_N g<=64*Y /\ lin3e105_skel.rN g=O /\
  den Rt 0inf=WOv (S p) *> [S0]^^rest *> den R 0inf /\ wordPriceR ka p rest /\
  forall l,start l (Dd *> [S0]^^w *> den R 0inf) -[tm]->+ Walk l (Z.to_N v::leftOf ws) (g+2)%N Rt.
Proof.
 intros P Y J Q N Nl T0 T8 Tm V6 Up PX XB Tn J1 W W4 (i & m & Bi & Run).
 destruct (gap_range ka j q n T J Q N Nl T0 T8 Tm Up PX XB) as (G & G4).
 assert (Pt:(2<=P)%nat) by (unfold P,PK;lia).
 destruct (drops_priceR ka q n T i m w ltac:(fold P;lia) ltac:(fold P;lia) Tn Bi Up PX XB W W4) as (Sc0 & Wp).
 assert (Y1:1000000<=Y) by (assert (1*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia);lia).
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
