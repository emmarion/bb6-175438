From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d28_to_d44_partial e12_to_e17_bval e48_to_e88_norm e51_to_e93_frz e82_to_e90_run
 e86_to_e90_vfin e90_endd_to_res.
From BusyCoq Require BB62 Helper.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3e15_psi lin3e82_word lin3e86_obj lin3e51_wake lin3e51_wakef.
Import lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d28_dd lin3e50_btrain lin3e15_psi lin3e17_val lin3e17_any lin3e82_tok lin3e82_word
 lin3e86_obj lin3e86_ogo lin3e88_pure lin3e51_wake lin3e51_wakef lin3e51_sweepv lin3e51_vseg lin3e90_v1 lin3e90_endd lin3e90_res lin3e93_frz.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive kd := KE | K1 | KV.
Definition isV (k : kd) : bool := match k with KV => true | _ => false end.
Definition kT (k : kd) : tailT := match k with KE => tE | _ => t1 end.
Definition sst : Type := (kd * list nat * nat * Z)%type.
Definition cfgK (k : kd) (Hd : list nat) (W : list ps) (l : side) (n : nat) (r : side) : Q * tape :=
  cfgR l n (rin (isV k) Hd W) (tc (tin (isV k) (kT k) W) *> r).
Definition cfgS (s : sst) := let '(k, Hd, _, _) := s in cfgK k Hd.
Definition Rep (s : sst) (W : list ps) (G : N) : Prop :=
  let '(k, Hd, q, Iv) := s in W <> [] /\ length W = q /\ hok Hd = true /\ (Eh Hd W = Iv + Z.of_N G)%Z.
Definition p4 (q : nat) : Z := Z.shiftl 1 (2 * Z.of_nat q).
Lemma p4_eq q : p4 q = (4 ^ Z.of_nat q)%Z.
Proof. unfold p4. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.pow_mul_r by lia. change (2 ^ 2)%Z with 4%Z. lia. Qed.
Definition mqZ (z : Z) : Z := (4 * z * z + 12 * z + 6)%Z.
Definition mdZ (z : Z) : Z := (2 * (2 * z + 1) * (z + 1) + 1)%Z.
Definition mrZ (z : Z) : Z := (4 * z * (4 * z * z + 12 * z) + 1)%Z.
Definition mfZ (z : Z) : Z := (2 * (2 * z + 1) * (z + 1) + 4 * z * z + 4 * z + 8)%Z.
Lemma mq_Z q : mqZ (Z.of_nat q) = Z.of_nat (mq q). Proof. unfold mqZ, mq. lia. Qed.
Lemma md_Z q : mdZ (Z.of_nat q) = Z.of_nat (md q). Proof. unfold mdZ, md. lia. Qed.
Lemma mr_Z q : mrZ (Z.of_nat q) = Z.of_nat (mr q). Proof. unfold mrZ, mr. lia. Qed.
Lemma mf_Z q : mfZ (Z.of_nat q) = Z.of_nat (mf q). Proof. unfold mfZ, mf. lia. Qed.
Definition bres (Iv : Z) : nat := Z.to_nat ((- Iv) mod 4).
Definition lval (Hd : list nat) (q : nat) (Iv : Z) : Z := (Iv + Z.of_nat (bres Iv) + hv Hd * p4 (S q))%Z.
Lemma bres_spec Iv : exists d, (- Iv = 4 * d + Z.of_nat (bres Iv))%Z /\ bres Iv < 4.
Proof.
  unfold bres. pose proof (Z.mod_pos_bound (- Iv) 4 ltac:(lia)) as HB. pose proof (Z_div_mod_eq_full (- Iv) 4) as HD.
  exists ((- Iv) / 4)%Z. split; lia.
Qed.
Lemma Ew4 w : exists a, (Ew w = 4 * a)%Z.
Proof.
  induction w as [|x v [a IH]]; [exists 0%Z; reflexivity|]. cbn [Ew]. rewrite p4S, IH.
  exists (edg x * 4 ^ Z.of_nat (length v) + a)%Z. lia.
Qed.
Lemma Eh4 Hd W : exists a, (Eh Hd W = 4 * a)%Z.
Proof. destruct (Ew4 W) as [a E]. unfold Eh. rewrite p4S, E. exists (a - hv Hd * 4 ^ Z.of_nat (length W))%Z. lia. Qed.
Lemma inOK_k k W : W <> [] -> inOK (isV k) (kT k) W.
Proof. destruct k; cbn [isV kT inOK]; auto. Qed.
Lemma Eh_snoc Hd X x : (Eh Hd (X ++ [x]) = 4 * Eh Hd X + 4 * edg x)%Z.
Proof. unfold Eh. rewrite Ew_app, length_app. cbn [Ew length]. rewrite Nat.add_1_r, !p4S. change (4 ^ Z.of_nat 0)%Z with 1%Z. lia. Qed.
Lemma head_of Z h E : okG Z -> (1 <= idx Z)%N -> h <= 1 -> Eh [h] Z = E ->
  ((0 <= E)%Z -> h = 0) /\ ((E < -5 * Z.of_nat (length Z))%Z -> h = 1).
Proof.
  intros HZ HI Hh HE. unfold Eh, hv in HE. pose proof (Ew_ub Z) as HU.
  destruct (okG_blk Z HZ) as (Hf & _ & _). pose proof (idx3 Z Hf) as E3. rewrite Ew_Ev in E3. pose proof (cellsW_le Z) as HC.
  pose proof (p4pos (S (length Z))) as HP. split; intro H; h01 h; lia.
Qed.
Definition vmk (s : sst) (h : N) : option sst :=
  let '(k, Hd, q, Iv) := s in
  let L := lval Hd q Iv in let qz := Z.of_nat q in let hz := Z.of_N h in
  match k with
  | KE => match bres Iv with
          | 3 => if ((4 * qz + 8 <=? L) && (16 * qz + 24 <=? hz))%Z then Some (KE, Hd, S q, 4 * Iv + 4 - hz)%Z else None
          | _ => if (0 <=? L)%Z then Some (KE, Hd, S q, 4 * Iv + 4 - hz)%Z else None
          end
  | K1 => match bres Iv with
          | 0 => if (0 <=? L)%Z then Some (K1, Hd, S q, 4 * Iv + 4 - hz)%Z else None
          | 1 => if ((8 * qz + 1 <=? L) && (L + 8 <=? p4 (S q)) && (32 * qz + 28 <=? hz))%Z then Some (K1, Hd, S q, 4 * Iv + 28 - hz)%Z else None
          | 2 => if ((0 <=? L) && (4 <=? hz))%Z then Some (K1, Hd, S q, 4 * Iv + 4 - hz)%Z else None
          | _ => if ((12 * qz + 6 <=? L) && (48 * qz + 40 <=? hz))%Z then Some (K1, Hd, S q, 4 * Iv + 28 - hz)%Z else None
          end
  | KV => match bres Iv with
          | 0 => if (0 <=? L)%Z then Some (KV, Hd, S q, 4 * Iv + 4 - hz)%Z else None
          | 1 => match Hd with
                 | [hd] => if ((Z.of_nat hd <=? 1) && (12 <=? L) && (L + 8 * (mqZ (Z.of_nat q) + 1) + 24 * qz <=? p4 (S q) * (Z.of_nat hd + 1) + 4)
                               && (4 * (mqZ (Z.of_nat q) + 1) + 12 * qz <=? hz))%Z
                           then Some (K1, [], q, (- Iv + 3 + p4 (S q)) / 2 - hz)%Z else None
                 | _ => let F := ((- Iv + 3 + 2 * p4 q) / 2)%Z in let cb := (4 * (mqZ (Z.of_nat q) + 1) + 32 * qz)%Z in
                        if ((2 <=? qz) && (12 <=? L) && (L + 8 * (mqZ (Z.of_nat q) + 1) + 64 * qz <=? p4 (S q) + 4) && (cb <=? hz))%Z
                        then (if (0 <=? F - cb)%Z then Some (K1, [0%nat], (q - 1)%nat, F - hz)%Z
                              else if (F <? -5 * qz)%Z then Some (K1, [1%nat], (q - 1)%nat, F - hz)%Z else None)
                        else None
                 end
          | 2 => if ((16 * qz + 44 <=? L) && (16 * qz + 28 <=? hz))%Z then Some (KE, Hd, q, Iv - 14 - hz)%Z else None
          | _ => if ((16 * qz + 52 <=? L) && (16 * qz + 32 <=? hz))%Z then Some (KE, Hd, q, Iv - 17 - hz)%Z else None
          end
  end.
Ltac bools := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H
  | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
  | H : (_ <=? _)%N = true |- _ => apply N.leb_le in H
  end.
Lemma Some_inj {A} (a b : A) : Some a = Some b -> a = b.
Proof. intro H. injection H as H. exact H. Qed.
Lemma pure_mk k Hd X g x l n r : inOK (isV k) (kT k) X -> pureC (isV k) (kT k) g = Some x ->
  cfgK k Hd X l n ([S0]^^g *> mk6 *> r) = cfgK k Hd (X ++ [x]) l n r.
Proof.
  intros HI HP. pose proof (mabs_run _ _ _ _ _ _ _ l n r (mabs_pure (isV k) (kT k) Hd X g x HP HI)) as RM.
  cbn [lpow Str_app] in RM. destruct RM as [[_ E1]|[E1 _]]; [|lia]. exact E1.
Qed.
Lemma pure_end Hd X g o S vo l n r : pureO o g = Some (S, vo) ->
  cfgR l n (regP Hd X) (tc tE *> [S0]^^g *> ocells o *> r) = cfgR l n (rin vo Hd (X ++ S)) (tc (tin vo t1 (X ++ S)) *> r).
Proof.
  intro HP. destruct (oid_pure Hd X g o S vo HP) as (Zr & T' & EO & ER & ET & HS).
  rewrite (lin3e86_ogo.oid_ident (regP Hd X) g o Zr T' l n r EO), ER, ET. reflexivity.
Qed.
Lemma len_ne (Z X : list ps) j : length Z = j + length X -> X <> [] -> Z <> [].
Proof. intros LZ HX E. subst Z. destruct X; [congruence|cbn [length] in LZ; lia]. Qed.
Ltac mkmid h := let c := fresh in let r := fresh in intros c r;
  destruct (Nat.le_gt_cases c (N.to_nat h)) as [?|?]; [left|right; lia];
  replace (N.to_nat h) with (c + (N.to_nat h - c)) at 1 by lia; rewrite zsplit; reflexivity.
Fixpoint vtrain (s : sst) (hs : list N) : option sst :=
  match hs with [] => Some s | h :: t => match vmk s h with Some s1 => vtrain s1 t | None => None end end.
Definition endc (o : bool) : list Sym := if o then Dd else Db.
Definition vend (s : sst) (o : bool) (g : N) : option sst :=
  let '(k, Hd, q, Iv) := s in
  let L := lval Hd q Iv in let qz := Z.of_nat q in let gz := Z.of_N g in let b := bres Iv in let bz := Z.of_nat (bres Iv) in
  match k with
  | KE => if ((b <? 3)%nat && (0 <=? L)%Z)%bool
          then Some (if o then (KV, Hd, (3 + q)%nat, 64 * Iv + 80 - gz)%Z else (K1, Hd, (2 + q)%nat, 16 * Iv + 16 - gz)%Z) else None
  | K1 => if Nat.even b then
            if o then
              match Hd with
              | [hd] => if ((Z.of_nat hd <=? 1) && (4 * bz <=? L)
                            && (32 * L + 4 * (mdZ (Z.of_nat q) + 1) + 12 * qz + 88 <=? 128 * p4 q * (Z.of_nat hd + 1))
                            && (4 * (mdZ (Z.of_nat q) + 1) + 12 * qz + 40 <=? gz))%Z
                        then Some (KE, [], (3 + q)%nat, -32 * Iv - 48 + 128 * p4 q - gz)%Z else None
              | _ => let F := (-32 * Iv - 48 + 64 * p4 q)%Z in let cb := (4 * (mdZ (Z.of_nat q) + 1) + 32 * qz + 76)%Z in
                     if ((4 * bz <=? L) && (32 * L + 4 * (mdZ (Z.of_nat q) + 1) + 32 * qz + 124 <=? 128 * p4 q) && (cb <=? gz))%Z
                     then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], (2 + q)%nat, F - gz)%Z
                           else if (F <? -5 * (qz + 2))%Z then Some (KE, [1%nat], (2 + q)%nat, F - gz)%Z else None)
                     else None
              end
            else if ((qz + 4 * bz <=? L) && (32 * qz + 72 <=? gz))%Z then Some (KV, Hd, (3 + q)%nat, 64 * Iv + 152 - gz)%Z else None
          else None
  | KV => if o then
            match b with
            | 1 => if ((12 <=? L) && (4 * (mrZ (Z.of_nat q) + 1) + 12 * qz + 48 <=? 4 * L) && (4 * (mrZ (Z.of_nat q) + 1) + 12 * qz + 16 <=? gz))%Z
                   then Some (KE, Hd, S q, 4 * Iv - 28 - gz)%Z else None
            | 2 => if ((qz + 28 <=? L) && (16 * qz + 52 <=? gz))%Z then Some (KV, Hd, (2 + q)%nat, 16 * Iv - 208 - gz)%Z else None
            | 3 => if ((qz + 32 <=? L) && (16 * qz + 56 <=? gz))%Z then Some (KV, Hd, (2 + q)%nat, 16 * Iv - 256 - gz)%Z else None
            | _ => None
            end
          else
            match b with
            | 2 => if ((4 * qz + 28 <=? L) && (16 * qz + 40 <=? gz))%Z then Some (K1, Hd, S q, 4 * Iv - 56 - gz)%Z else None
            | 3 => if ((4 * qz + 33 <=? L) && (16 * qz + 44 <=? gz))%Z then Some (K1, Hd, S q, 4 * Iv - 68 - gz)%Z else None
            | _ => None
            end
  end.
Lemma Eh_app2 Hd X x y : (Eh Hd (X ++ [x; y]) = 16 * Eh Hd X + 16 * edg x + 4 * edg y)%Z.
Proof. replace (X ++ [x; y]) with ((X ++ [x]) ++ [y]) by (rewrite <- app_assoc; reflexivity). rewrite !Eh_snoc. lia. Qed.
Lemma Eh_app3 Hd X x y z : (Eh Hd (X ++ [x; y; z]) = 64 * Eh Hd X + 64 * edg x + 16 * edg y + 4 * edg z)%Z.
Proof. replace (X ++ [x; y; z]) with ((X ++ [x; y]) ++ [z]) by (rewrite <- app_assoc; reflexivity). rewrite Eh_snoc, Eh_app2. lia. Qed.
Lemma app_ne (X S : list ps) : X <> [] -> X ++ S <> [].
Proof. intros H E. apply app_eq_nil in E. tauto. Qed.
Lemma dts_dtsN p : map N.to_nat (dtsN p) = dts p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN dts map]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq. f_equal. lia. Qed.
Definition vfrz (s : sst) (p : nat) (g2 : N) : option sst :=
  let '(k, Hd, q, Iv) := s in
  let L := lval Hd q Iv in let qz := Z.of_nat q in let bz := Z.of_nat (bres Iv) in let room := Z.of_N (6 * LpN p) in
  match k with
  | KE => if (bchk p g2 && Nat.odd (bres Iv))%bool then
            match Hd with
            | [hd] => if ((Z.of_nat hd <=? 1) && (4 * (bz - 1) <=? L)
                          && (2 * L + 4 * (mfZ (Z.of_nat q) + 1) + 12 * qz + 14 <=? 8 * p4 q * (Z.of_nat hd + 1))
                          && (4 * (mfZ (Z.of_nat q) + 1) + 12 * qz + 12 <=? room))%Z
                      then Some (KE, [], S q, -2 * Iv - 4 + 8 * p4 q - room)%Z else None
            | _ => let F := (-2 * Iv - 4 + 4 * p4 q)%Z in let cb := (4 * (mfZ (Z.of_nat q) + 1) + 32 * qz + 8)%Z in
                   if ((1 <=? qz) && (4 * (bz - 1) <=? L) && (2 * L + 4 * (mfZ (Z.of_nat q) + 1) + 32 * qz + 10 <=? 8 * p4 q) && (cb <=? room))%Z
                   then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], q, F - room)%Z
                         else if (F <? -5 * qz)%Z then Some (KE, [1%nat], q, F - room)%Z else None)
                   else None
            end
          else None
  | _ => None
  end.
Definition vobj (s : sst) (o : sobj) : option sst :=
  match o with
  | OA gs g => match vtrain s gs with Some s1 => vend s1 true g | None => None end
  | OT hs g => match vtrain s hs with Some s1 => vend s1 false g | None => None end
  | OB p g2 => match vfrz s p g2 with
               | Some s1 => match vtrain s1 (dtsN p) with Some s2 => vend s2 false (g2 - bneed p) | None => None end
               | None => None
               end
  end.
Fixpoint vtrainD (s : sst) (q0 m : nat) : option sst :=
  match m with O => Some s | S m' => match vmk s (6 * lin3e0_fastphi.LpF (q0 + m')) with Some s1 => vtrainD s1 q0 m' | None => None end end.
Lemma vtrainD_eq q0 m : forall s, vtrainD s q0 m = vtrain s (dsegN q0 m).
Proof. induction m as [|m IH]; intro s; [reflexivity|]. cbn [vtrainD dsegN vtrain]. destruct (vmk s _); [apply IH|reflexivity]. Qed.
Lemma vtrain_app a : forall s b, vtrain s (a ++ b) = match vtrain s a with Some s1 => vtrain s1 b | None => None end.
Proof. induction a as [|h a IH]; intros s b; [reflexivity|]. cbn [app vtrain]. destruct (vmk s h); [apply IH|reflexivity]. Qed.
