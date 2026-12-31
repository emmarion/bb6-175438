(* A contact merges with the train in front of it whenever its price leaves 8/15 of a train (full_merge). Neither the digits of the register nor its bank matter.
   The register falls through the train and settles in the first blanks behind it (one_fall.fall_long). *)
From L3 Require Import d0_to_e18_cycle e15_to_e17_bval e17_to_e54_endl e19_to_e29_pass e22_aend_to_aend e35_to_e702_origin e37_to_e127_toti one_fall
 e772_bounds_to_bounds e9_to_e16_pi r2_to_r6_sym.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3s7_blk lin3e15_psi lin3c1_entry landing.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Unset Lia Cache. Unset Nia Cache.
Import lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_word lin3e9_unit lin3e17_any.
Local Open Scope Z_scope.
Local Notation q4 n := (4 ^ Z.of_nat n).

Import lin3e20_zone lin3e27_merge lin3e38_sz lin3e702_origin lin3e16_turn lin3r20_round lin3e35_hcr lin3e35_kap lin3r20_jumpc lin3e17_law lin3e38_lvk
 lin3e772_index.
(* A contact merges whenever its price leaves 8/15 of a train. *)
Theorem full_merge P x G a b : RegSz P -> contactData P x G a b -> 15 * chargeAt P x <= 352 * q4 P ->
  exists i m c, merges P a b G i m c /\ costData P x i m c.
Proof.
  intros R Data Max. pose proof Data as (Ha & HG & B & U). pose proof (proj1 R) as Big.
  set (hb := (LpN (S P) <? a)%N). set (rho := (if hb then a - LpN (S P) - 1 else a - 1)%N). set (w := blkN (S P) rho).
  pose proof (pow4_L P) as F1. pose proof (LpN_lin P) as LL. rewrite !q4S in F1.
  assert (A1 : (1 <= a)%N).
  { destruct (N.eq_dec a 0) as [->|]; [exfalso|lia]. pose proof (bOf_psi (S P) 0 ltac:(lia)) as E. rewrite (psiO_R P R), (cQ_R P R) in E.
    rewrite (KR_R P R) in B. unfold chargeAt in Max. lia. }
  assert (I : (rho < LpN (S P))%N) by (unfold rho, hb; destruct (N.ltb_spec (LpN (S P)) a); lia).
  assert (Iw : idx w = rho) by (apply idx_blkN; exact I). assert (K : okG w) by (apply blk_okG; exact I).
  assert (L : length w = S P) by apply blkN_length.
  assert (Ea : stOf (S P) hb (idx w) = a).
  { rewrite Iw. unfold stOf, offR, rho, hb. cbn [isOdd levF]. destruct (N.ltb_spec (LpN (S P)) a); cbn [regN N.eqb Pos.eqb]; lia. }
  pose proof (entry_price (S P) hb w K L) as E. rewrite Ea in E. pose proof (origin_shift P) as O. pose proof (D0_R P R) as D.
  assert (Q : forall h, Cw (S P) h + bank h (S P) = Cw (S P) false) by (intros []; cbn [bank]; lia).
  set (y := Ew w + bank hb (S P) - Z.of_N (G - 2)).
  assert (Y : y = 24 * q4 P - chargeAt P x) by (unfold y, chargeAt; specialize (Q hb); rewrite !q4S in *; lia).
  assert (Vy : Ew w + bank hb (S P) - Z.of_N (G - 2) = y) by reflexivity. clearbody y.
  pose proof (q4_pos P) as Pp. pose proof (p4_lin P ltac:(lia)) as Lin.
  assert (Even : (2 | y)) by (exists (2 * (6 * q4 P - 3 * Z.of_nat P - 4 - x)); rewrite Y; unfold chargeAt; ring).
  assert (R0 : Reg (S P) hb w G y) by (split; [exact K|split; [exact L|split; [lia|exact Vy]]]).
  destruct (proj1 (long_fall P (S P) hb w G y ltac:(lia) ltac:(lia) Even ltac:(lia) R0)) as (W & c & Ku & J & Fee & Val & Run).
  destruct (Run (N.to_nat b)) as (m & C & Path). rewrite N2Nat.id in C.
  replace (S P + P + 3)%nat with (PEof P) in J, Path by (unfold PEof; lia).
  exists (idx W), (N.of_nat m), c. split.
  + pose proof (proj1 (proj2 (okG_blk _ Ku))) as Rg. rewrite J in Rg. split; [exact Rg|]. split; [clear - Fee Big Lin; lia|]. intros g l r Hg. rewrite Nat2N.id.
    destruct (reg_phi _ hb _ K L) as [Reg _]. rewrite Ea, (proj1 (phiFN_O _ _)) in Reg. rewrite Reg.
    exact (Path g l r Hg).
  + pose proof (idx3 _ (okG_fex _ Ku)) as I3. pose proof (lin3e29_pass.psiE_G _ _ Ku J) as F. rewrite J in I3.
    pose proof (PE_exact P R) as PE. pose proof (OG_exact P R) as OG. pose proof (KR_R P R) as KK. cbv zeta in PE, OG.
    assert (V : Ew W + Z.of_N c = 128 * q4 P * x + PEc (S P) (KR P) + 4 * Z.of_nat (PEof P) + 12).
    { pose proof (lin3e22_aend.exitV_15 P (S P) y) as V. rewrite Val. set (e := lin3e22_aend.exitV _ _ _) in *. rewrite lin3e22_aend.p16 in V. replace (S (S P + P)) with (P + S (S P))%nat in V by lia.
      rewrite q4_add, !q4S, Y in V. unfold chargeAt in V. clear - V PE. unfold PEof. lia. }
    assert (T : 3 * Z.of_N rho + bank hb (S P) + Z.of_nat (hdd hb) = 3 * Z.of_N a - 2).
    { pose proof (pow4_L (S P)) as F2. clear - F2 A1. unfold rho, hb. destruct (N.ltb_spec (LpN (S P)) a); cbn [hdd bank]; lia. }
    pose proof (idx3 w (okG_fex _ K)) as I0. rewrite L, Iw in I0. pose proof (qK_closed (P - 1)) as QK. replace (S (S (P - 1))) with (S P) in QK by lia.
    rewrite q4S in QK. destruct Data as (_ & _ & _ & Data).
    assert (O1 : OGc (S P) (KR P) - PEc (S P) (KR P) = 8 * Z.of_N (LpN P) + 11 * Z.of_nat P + 42) by (clear - PE OG F1; lia).
    split; [|rewrite F; clear - V; lia]. unfold PEof, chargeAt in *. clear - V O1 QK T I0 I3 C Data KK F1 Vy Y HG Big. lia.
Qed.
