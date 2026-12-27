(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c1_to_z09_cross e12_to_e40_clsx e17_to_f74_low e27_to_e38_up e30_to_e40_chk e36_to_e78_old e38_to_e772_index e39_to_w08_pow.
From L3 Require lin3e41_tow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e38_fin.
Import lin3e12_unit2 lin3e20_zone lin3e27_geo lin3e34_tr lin3e35_kap lin3e38_sz lin3e38_lvk lin3e38_k2 lin3e38_win.
Definition D02K (ka : nat) : Z := 12 * Z.of_nat (Pnx (PK ka)) + 16.
Definition M2K (ka : nat) : Z := (4 ^ Z.of_nat (Pnx (PK ka)) - (12 * Z.of_nat (Pnx (PK ka)) + 16)) / 4.
Definition lo2K (ka : nat) : Z := Z.of_N (RloN2 (Pnx (PK ka))).
Theorem lvk2_K ka : (3 <= ka)%nat ->
  LvK (Pnx (PK ka)) (ka + 5) (c2K ka) lam2 (kap2K ka) (lo2K ka) (M2K ka) false (ka + 5) (D02K ka).
Proof.
  intro Hk. exact (LvK_R (Pnx (PK ka)) (regP2 ka Hk) (ka + 5) (c2K ka) lam2 (kap2K ka) false (ka + 5) ltac:(unfold lam2; lia)
                     (wok2_K ka Hk) (mwin2_K ka Hk)).
Qed.
End lin3e38_fin.

Module lin3e41_inv.
Import lin3e20_zone lin3e27_geo lin3e35_kap lin3e36_resK lin3e38_cyc lin3e38_inv lin3e15_inst lin3e41_tow.
Section L2T.
Variable (ka:nat).
Variables (h2 : nat) (c2 kap2 lo2 M2 : Z) (ent : bool) (k02 : nat) (D02 : Z).
Variables kc0 jc kk : nat.
Definition d2T : ldat := mkLd ucfz (Pnx (PK ka)) h2 c2 lam2 kap2 lo2 M2 ent k02 D02 kc0 jc kk.
End L2T.
End lin3e41_inv.

Module lin3e41_fin.
Import lin3k_phi lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e15_inst lin3e40_lvg lin3e38_k2 lin3e39_inst lin3e38_lvl lin3e38_fin lin3e39_ncfz
 lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e41_inv.
Lemma lamT_S i : lamT (S i) = lamNext (lamT i). Proof. reflexivity. Qed.
Lemma kapT_S ka i : kapT ka (S i) = kapLv (lamT i) (kapT ka i) (PL ka (S i)). Proof. reflexivity. Qed.
Lemma PL_S ka i : PL ka (S i) = Pnx (PL ka i). Proof. reflexivity. Qed.
Theorem hresT ka j i : (3 <= ka)%nat -> (2 * S j <= PbK ka)%nat ->
  (kapNL (lamT i) (kapT ka i) (PL ka (S i)) + (lamNext (lamT i) - 1) * (cT ka (S i) mod mZ j)) mod mZ j = 0.
Proof.
  intros Hk Hj. pose proof (res_tower ka j (S i) Hk Hj) as H. rewrite kapT_S, lamT_S, kapLv_unf in H.
  apply res_modc; [apply mZ_pos|exact H].
Qed.
Lemma lam3_T : lam3 = lamT 1. Proof. reflexivity. Qed.
Lemma kap3K_T ka : kap3K ka = kapT ka 1. Proof. reflexivity. Qed.
Lemma lvg3_T ka : (3 <= ka)%nat ->
  LvG (ucz3 lin3k_phi.pA) (PL ka 2) (ka + 7) (c3h ka) (lamT 1) (kapT ka 1) (lo3K ka) (M3K ka) false (ka + 7) (D03K ka).
Proof. intro Hk. pose proof (lvg3_K ka Hk) as H. rewrite lam3_T, kap3K_T in H. exact H. Qed.
Lemma Hj9 ka : (3 <= ka)%nat -> (2 * S (ka + 9) <= PbK ka)%nat.
Proof. intro Hk. unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma c4h_eq ka : c4h ka = cT ka 2 mod mZ (ka + 9). Proof. reflexivity. Qed.
Definition d3K (ka kc jc kk : nat) : ldat :=
  mkLd (ucz3 lin3k_phi.pA) (PL ka 2) (ka + 7) (c3h ka) (lamT 1) (kapT ka 1) (lo3K ka) (M3K ka) false (ka + 7) (D03K ka) kc jc kk.
Definition d4K (ka kc jc kk : nat) : ldat :=
  mkLd ucb3 (PL ka 3) (ka + 9) (c4h ka) (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false (ka + 9) (D04K ka) kc jc kk.
Notation d2K ka kc jc kk := (d2T ka (ka + 5) (c2K ka) (kap2K ka) (lo2K ka) (M2K ka) false (ka + 5) (D02K ka) kc jc kk).
Lemma hres3_T ka : (3 <= ka)%nat -> (kapT ka 1 + (lamT 1 - 1) * c3h ka) mod mZ (ka + 7) = 0.
Proof. intro Hk. pose proof (hres3_h ka Hk) as H. rewrite lam3_T, kap3K_T in H. exact H. Qed.
Lemma hres4_T ka : (3 <= ka)%nat -> (kapT ka 2 + (lamT 2 - 1) * c4h ka) mod mZ (ka + 9) = 0.
Proof. intro Hk. rewrite c4h_eq. apply res_modc; [apply mZ_pos|]. exact (res_tower ka (ka + 9) 2 Hk (Hj9 ka Hk)). Qed.
Lemma ch23_K ka kc2 jc2 kk2 kc3 jc3 kk3 : (3 <= ka)%nat -> ChD (d2K ka kc2 jc2 kk2) (d3K ka kc3 jc3 kk3).
Proof.
  intro Hk. unfold ChD, d2T, d3K. cbn [dP dlam dkap dc dh].
  split; [reflexivity|]. split; [exact (lamT_S 0)|]. split; [|exact (hres3_T ka Hk)].
  rewrite <- kapLv_unf. exact (kapT_S ka 0).
Qed.
Lemma ch34_K ka kc3 jc3 kk3 kc4 jc4 kk4 : (3 <= ka)%nat -> ChD (d3K ka kc3 jc3 kk3) (d4K ka kc4 jc4 kk4).
Proof.
  intro Hk. unfold ChD, d3K, d4K. cbn [dP dlam dkap dc dh].
  split; [reflexivity|]. split; [exact (lamT_S 1)|]. split; [|exact (hres4_T ka Hk)].
  rewrite <- kapLv_unf. exact (kapT_S ka 1).
Qed.
Theorem tow34_K ka kc3 jc3 kk3 kc4 jc4 kk4 : (3 <= ka)%nat -> TowD [d3K ka kc3 jc3 kk3; d4K ka kc4 jc4 kk4].
Proof.
  intro Hk. cbn [TowD]. split; [exact (lvg3_T ka Hk)|]. split; [exact (ch34_K ka kc3 jc3 kk3 kc4 jc4 kk4 Hk)|].
  split; [exact (lvg4_K ka Hk)|]. split; exact I.
Qed.
Theorem tow3_K ka kc3 jc3 kk3 : (3 <= ka)%nat -> TowD [d3K ka kc3 jc3 kk3].
Proof. intro Hk. cbn [TowD]. split; [exact (lvg3_T ka Hk)|]. split; exact I. Qed.
End lin3e41_fin.

Module lin3e255_clock.
Import lin3e20_zone lin3e34_tr lin3e38_up lin3e41_tow.
Local Open Scope nat_scope.
Definition digit (s:lst) := match s with
 | (_,_,None,None)=>0 | (_,_,Some _,None)=>1
 | (_,_,None,Some _)=>2 | (_,_,Some _,Some _)=>3 end.
Lemma digit_lt s : digit s < 4.
Proof. destruct s as [[[rs G] [a|]] [b|]];cbn [digit];lia. Qed.
Definition closedTop (_ _:Z) (_:list lev) : option (N*list lev) := None.
End lin3e255_clock.

Module lin3e255_tick.
Import lin3e38_up lin3e41_tow lin3e41_inv lin3e40_lvg lin3e38_fin lin3e255_clock lin3e38_k2.
Local Open Scope nat_scope.
Definition root ka a b c :=
 d2T ka (ka+5) (c2K ka) (kap2K ka) (lo2K ka) (M2K ka) false (ka+5) (D02K ka) a b c.
Definition tick ds r ss ss' :=
 upT closedTop ds 0%Z r ss []=Some (0%N,ss',[]).
Lemma token_independent d ds r s t ss' X :
 tick (d::ds) r (s::t) ss' ->
 upT closedTop (d::ds) (Z.of_N X) r (s::t) []=Some (X,ss',[]).
Proof.
 unfold tick. destruct s as [[[rs G] [a|]] [b|]];cbn [upT];unfold upSd,upSP,upSF;cbv zeta.
 - match goal with |- context [match ?car with Some _ => _ | None => _ end] =>
     let ty:=type of car in unify ty (option (list Z * Z * Z));
     destruct car as [[[rs1 x] r1]|] end;[|discriminate].
   destruct (upT closedTop ds x r1 t []) as [[[u t'] zz]|];[|discriminate].
   destruct (_ && _)%bool;intro E;inversion E;subst;rewrite N2Z.id;reflexivity.
 - destruct (capSb _ _ _ _ _);intro E;inversion E;subst;rewrite N2Z.id;reflexivity.
 - destruct (capSb _ _ _ _ _);intro E;inversion E;subst;rewrite N2Z.id;reflexivity.
 - destruct (capSb _ _ _ _ _);intro E;inversion E;subst;rewrite N2Z.id;reflexivity.
Qed.
Lemma root_ok ka a b c : 3<=ka -> LvD (root ka a b c).
Proof. intro K. exact (LvK_LvG _ _ _ _ _ _ _ _ _ _ (lvk2_K ka K)). Qed.
End lin3e255_tick.

Module lin3e579_speed.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition speed i := (8*2^i)%nat.
Lemma scale_fours i : (4^Z.of_nat (speed i) | lamT i).
Proof.
 induction i as [|i IH].
 - exists 1042441. reflexivity.
 - rewrite lamT_S. destruct IH as [q Q].
   replace (speed (S i)) with (speed i+speed i)%nat by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
   rewrite Nat2Z.inj_add,Z.pow_add_r by lia.
   exists ((q*muL (lamT i))^2). unfold lamNext. rewrite Q. ring.
Qed.
Lemma scale_even i : Z.Even (lamT i).
Proof.
 destruct (scale_fours i) as [q E]. assert (H:(1<=speed i)%nat).
 { pose proof (Nat.pow_nonzero 2 i ltac:(lia)). unfold speed. lia. }
 exists (q*2*4^(Z.of_nat (speed i)-1)).
 rewrite E. replace (Z.of_nat (speed i)) with (Z.succ (Z.of_nat (speed i)-1)) at 1 by lia.
 rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma scale_age i t h r :
 (S h<=speed i*t)%nat -> (lamT i^Z.of_nat t*r) mod mZ h=0.
Proof.
 intro H. destruct (scale_fours i) as [q E].
 apply Z.mod_divide;[pose proof (mZ_pos h);lia|].
 exists (q^Z.of_nat t*r*4^(Z.of_nat (speed i*t)-Z.of_nat (S h))).
 unfold mZ. rewrite E,Z.pow_mul_l,<-Z.pow_mul_r,<-Nat2Z.inj_mul by lia.
 rewrite <-(Z.mul_assoc (q^Z.of_nat t*r)),<-Z.pow_add_r by lia.
 replace (Z.of_nat (speed i*t)-Z.of_nat (S h)+Z.of_nat (S h)) with (Z.of_nat (speed i*t)) by lia. ring.
Qed.
End lin3e579_speed.
