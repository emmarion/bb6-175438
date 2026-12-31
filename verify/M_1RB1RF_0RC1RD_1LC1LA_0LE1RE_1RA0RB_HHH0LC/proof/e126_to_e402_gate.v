(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e126_frz2.
From L3 Require Import d18_to_d26_hand lin3s7_blk e126_to_e133_vlife e17_to_e54_endl e54_to_e90_res e93_to_e191_boundary r_to_t_count b2_to_s3_walk
 e111_conv_to_int e90_endv_to_endv lin3e17_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e126_foldz.
Import lin3e51_wakef.
Definition bneedG (p : nat) : N := 8 * lin3b1_jump.LpN (p - 1) + 4 * N.of_nat p + 12 - N.of_nat (fzcl p).
End lin3e126_foldz.

Module lin3e126_read.
(* What one word does to a register, for all kinds, words and residues.
   reads : the table;  next : the register reached;  read_run : the machine does it, with the cells counted. *)
Export lin3d28_dd.
Import lin3s7_blk lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3e17_any lin3e82_word lin3e88_pure lin3e90_mark lin3e90_endw lin3e90_endv
 lin3e90_res lin3e93_hd0 lin3e93_nil lin3e93_sweep lin3e107_cfold lin3zg_core lin3e111_marg lin3e126_dv.
(* One reading appends `more` base-four digits, so it multiplies the value by 4^more. A turn first reflects the value in its range and gives one binary digit back. *)
Record row := Row { kind : kd; turn : bool; more : nat; plus : Z; low : Z; fee : Z }.
Definition reads (k : kd) (w : word) (b : nat) (z : Z) : option row :=
  match k, w, b with
  | KE, Mark, 3 => Some (Row KE false 1 4 (4 * z + 8) (16 * z + 24))
  | KE, Mark, _ => Some (Row KE false 1 4 0 0)
  | KE, Wide, _ => Some (Row KE true 2 (-32) 2 (4 * (passesZ z + 1) + 32 * z + 40))
  | KE, _, 3 => None
  | KE, Long, _ => Some (Row KV false 3 80 0 0)
  | KE, Short, _ => Some (Row K1 false 2 16 0 0)
  | K1, Mark, 0 => Some (Row K1 false 1 4 0 0)
  | K1, Mark, 2 => Some (Row K1 false 1 4 0 4)
  | K1, Mark, _ => Some (Row K1 false 1 28 (12 * z + 6) (48 * z + 40))
  | K1, Long, (0 | 2) => Some (Row KE true 3 (-96) 8 (4 * (passesZ z + 1) + 32 * z + 76))
  | K1, Short, (0 | 2) => Some (Row KV false 3 152 (z + 8) (32 * z + 72))
  | K1, Wide, 2 => Some (Row K1 true 2 16 8 (4 * (passesZ z + 1) + 32 * z + 44))
  | KV, Mark, 0 => Some (Row KV false 1 4 0 0)
  | KV, Mark, 1 => Some (Row K1 true 0 3 12 (4 * (passesZ z + 1) + 32 * z))
  | KV, Mark, _ => Some (Row KE false 0 (-8 - 3 * Z.of_nat b) (16 * z + 52) (16 * z + 32))
  | KV, Long, 1 => Some (Row KE false 1 (-28) (passesZ z + 3 * z + 13) (4 * (passesZ z + 1) + 12 * z + 16))
  | KV, Long, (2 | 3) => Some (Row KV false 2 (-112 - 48 * Z.of_nat b) (z + 32) (16 * z + 56))
  | KV, Short, (2 | 3) => Some (Row K1 false 1 (-32 - 12 * Z.of_nat b) (4 * z + 33) (16 * z + 44))
  | _, _, _ => None
  end.
Definition next (e : row) (s : sst) (g : Z) : sst :=
  let '(_, Hd, q, Iv) := s in
  if turn e then
    let V := ((p4 (more e) * (zl s - Iv) + plus e) / 2)%Z in
    match Hd with
    | [] => (kind e, [if (V <? 0)%Z then 1%nat else 0%nat], (more e + q - 1)%nat, V - g)%Z
    | _ => (kind e, [], (more e + q)%nat, V - g)%Z
    end
  else (kind e, Hd, (more e + q)%nat, p4 (more e) * Iv + plus e - g)%Z.
(* the value lies lo above the lower end of its digits and hi below the next carry; without a head digit the other half of the range is allowed as well *)
Definition Span (s : sst) (lo hi : Z) : Prop :=
  let '(k, Hd, q, Iv) := s in
  match Hd with
  | [] => (lo <= Iv <= 2 * p4 q - hi)%Z \/ (2 * p4 q + hi <= Iv <= 4 * p4 q - hi)%Z
  | [hd] => hd <= 1 /\ (lo <= Iv + Z.of_nat hd * (4 * p4 q) <= 4 * p4 q - hi)%Z
  | _ => False
  end.
(* room for the reading: the value must cover the digits it repairs, and a turn must keep its price clear of the carry *)
Definition roomy (e : row) (s : sst) : Prop :=
  let '(k, Hd, q, Iv) := s in
  if turn e then 2 <= q /\ exists hi, Span s (low e) hi /\ (2 * fee e + 16 * Z.of_nat q + 300 <= p4 (more e) * hi)%Z
  else (low e <= lval Hd q Iv /\ (k = K1 -> plus e = 28 -> lval Hd q Iv + 8 <= p4 (S q)))%Z.

Lemma p4_0 : p4 0 = 1%Z. Proof. reflexivity. Qed.
Lemma p4_1 : p4 1 = 4%Z. Proof. reflexivity. Qed.
Lemma p4_2 : p4 2 = 16%Z. Proof. reflexivity. Qed.
Lemma p4_3 : p4 3 = 64%Z. Proof. reflexivity. Qed.
Local Opaque p4 passesZ.
Definition Room (e : row) (s : sst) (g : Z) : Prop := (fee e <= g)%Z /\ roomy e s.
(* The three ways to land, for any row, object and room R; c is the number of blanks used, and g the gap that the value is measured against.
   land_keep : the head digits stay;  land_turn : a head digit is used up;
   land_turn0 : without a head digit the sign of the reflected value gives the new one. *)
Lemma land_keep k Hd q Iv e g b X R obj beh Z kk c : turn e = false -> hok Hd = true -> X <> [] -> length X = q ->
  length Z = more e + q -> (Eh Hd Z + Z.of_nat c - Z.of_nat R = p4 (more e) * Iv + plus e - g)%Z -> c <= R ->
  (forall l n r, cfgK k Hd X l n ([S0]^^b *> obj r) -[tm]->* cfgK (kind e) Hd Z l (3 * kk + n) ([S0]^^(R - c) *> beh r)) ->
  Lands k (kind e) Hd b X R obj beh (next e (k, Hd, q, Iv) g).
Proof.
  intros T HH NE LX LZ E C Run. exists Hd, Z, kk, c. unfold next. rewrite T.
  split; [intros ->; destruct X; [congruence|cbn [length] in *; lia]|]. split; [exact HH|]. split; [exact C|].
  split; [apply sst_eq; lia|exact Run].
Qed.
Lemma land_turn k h q Iv e g b X R obj beh Z kk c : turn e = true -> X <> [] -> length X = q ->
  length Z = more e + q -> (2 * (Eh [] Z + Z.of_nat c - Z.of_nat R + g) = p4 (more e) * (4 * p4 q - Iv) + plus e)%Z -> c <= R ->
  (forall l n r, cfgK k [h] X l n ([S0]^^b *> obj r) -[tm]->* cfgK (kind e) [] Z l (3 * kk + n) ([S0]^^(R - c) *> beh r)) ->
  Lands k (kind e) [h] b X R obj beh (next e (k, [h], q, Iv) g).
Proof.
  intros T NE LX LZ E C Run. exists (@nil nat), Z, kk, c. unfold next, zl. rewrite T.
  split; [intros ->; destruct X; [congruence|cbn [length] in *; lia]|]. split; [reflexivity|]. split; [exact C|].
  split; [apply sst_eq; lia|exact Run].
Qed.
Lemma land_turn0 k q Iv e g b X R obj beh h Z kk c hi : turn e = true -> 2 <= q -> okG Z -> h <= 1 -> length X = q -> more e <= 3 ->
  S (length Z) = more e + q -> (2 * (Eh [h] Z + Z.of_nat c - Z.of_nat R + g) = p4 (more e) * (2 * p4 q - Iv) + plus e)%Z -> (-100 <= plus e <= 100)%Z -> (0 <= g - Z.of_nat R <= 6)%Z ->
  (Iv <= 2 * p4 q - hi \/ 2 * p4 q + hi <= Iv)%Z -> (2 * Z.of_nat c + 16 * Z.of_nat q + 300 <= p4 (more e) * hi)%Z -> c <= R ->
  (forall l n r, cfgK k [] X l n ([S0]^^b *> obj r) -[tm]->* cfgK (kind e) [h] Z l (3 * kk + n) ([S0]^^(R - c) *> beh r)) ->
  Lands k (kind e) [] b X R obj beh (next e (k, [], q, Iv) g).
Proof.
  intros T Q2 OK Hh LX M3 LZ E P D B F C Run. destruct (head_of Z h _ OK Hh eq_refl) as [D0 D1].
  assert (S : (0 <= Eh [h] Z + Z.of_nat c - Z.of_nat R + g)%Z /\ h = 0 \/ (Eh [h] Z + Z.of_nat c - Z.of_nat R + g < 0)%Z /\ h = 1).
  { pose proof (four_pos (more e)). destruct B as [B|B]; [left|right].
    - assert (p4 (more e) * hi <= p4 (more e) * (2 * p4 q - Iv))%Z by (apply Z.mul_le_mono_nonneg_l; lia). split; [lia|apply D0; lia].
    - assert (p4 (more e) * (2 * p4 q - Iv) <= p4 (more e) * - hi)%Z by (apply Z.mul_le_mono_nonneg_l; lia). split; [lia|apply D1; lia]. }
  exists [h], Z, kk, c. unfold next, zl. rewrite T. rewrite <- E, (Z.mul_comm 2), Z.div_mul by lia.
  split; [intros ->; cbn [length] in *; lia|]. split; [apply Nat.leb_le; lia|]. split; [exact C|]. split; [|exact Run].
  cbv zeta. destruct S as [[S ->]|[S ->]]; [rewrite (proj2 (Z.ltb_ge _ 0)) by lia|rewrite (proj2 (Z.ltb_lt _ 0)) by lia]; apply sst_eq; lia.
Qed.

(* a row: its machine law, and the comparison of constants *)
Ltac triv := first [assumption|reflexivity].
Ltac nums := cbn [turn kind more plus low fee]; rewrite ?p4_0, ?p4_1, ?p4_2, ?p4_3.
Ltac law L Q := match goal with NE : ?X <> [] |- _ => pose proof (L X) as Q; unfold Kept, Turned in Q; cbn [length hv Z.of_nat Pos.of_succ_nat Z.add Pos.add] in Q; rewrite <- ?p4_eq in Q end; feed Q.
Ltac ready c RL := let l := fresh in let n := fresh in let r := fresh in intros l n r; cbv beta; rewrite (blank_split c _ r) by eassumption; first [apply RL|apply progress_evstep; apply RL].
Ltac keeps L := match goal with |- context[N.to_nat ?g] => rewrite ?passes_Z in *; let Q := fresh in law L Q; destruct Q as (Z & kk & c & A1 & A3 & A4 & A5 & RL);
  assert (c <= N.to_nat g) by lia; apply (land_keep _ _ _ _ _ _ _ _ _ _ _ Z kk c); nums; [reflexivity|triv|triv|triv|lia|lia|triv|ready c RL] end.
Ltac turned L := lazymatch goal with R : 2 <= _ /\ _ |- Lands _ _ ?H _ _ (N.to_nat ?g) _ _ _ => let Q := fresh in let Q2 := fresh in let hi := fresh "hi" in let Sp := fresh in let P := fresh in
  destruct R as (Q2 & hi & Sp & P); rewrite ?p4_0, ?p4_1, ?p4_2, ?p4_3 in P; rewrite ?passes_Z in *;
  destruct H as [|hd [|? ?]]; cbn [Span] in Sp; [| |contradiction]; unfold lval in *; cbn [hv] in *;
  match goal with |- Lands _ _ ?H _ _ _ _ _ _ => law (fun X => L H X) Q end;
  destruct Q as (Hd' & Z & kk & c & A0 & N0 & A1 & A3 & A4 & A5 & RL); cbn [length] in N0, A3, A4;
  [destruct Hd' as [|h9 [|? ?]]; [discriminate N0| |discriminate A0]; apply Nat.leb_le in A0; clear N0;
   assert (c <= N.to_nat g) by lia; apply (land_turn0 _ _ _ _ _ _ _ _ _ _ h9 Z kk c hi); nums;
   [reflexivity|triv|triv|triv|triv|lia|lia|lia|lia|lia|lia|lia|triv|ready c RL]
  |destruct Hd'; [|exfalso; clear - N0; cbn [length] in N0; lia]; clear N0 A0;
   assert (c <= N.to_nat g) by lia; apply (land_turn _ _ _ _ _ _ _ _ _ _ _ Z kk c); nums; [reflexivity|triv|triv|lia|lia|triv|ready c RL]] end.
Ltac keepsV p g := let L := fresh in match goal with |- Lands _ _ ?H _ _ _ _ _ _ => pose proof (contactV p g H) as L end; unfold valueV in L; cbn [rightPair extraPairs] in L; lin3zg_core.pw; keeps L.
Lemma evstep_refl' (c d : Q * tape) : c = d -> c -[tm]->* d. Proof. intros ->. apply evstep_refl. Qed.
Ltac pureR S := lazymatch goal with NE : ?X <> [], E : Eh ?Hd ?X = _ |- _ => apply (land_keep _ _ _ _ _ _ _ _ _ _ _ (X ++ S) 0 0); nums;
  [reflexivity|triv|triv|triv|rewrite length_app; cbn [length]; lia|rewrite ?Eh_app3, ?Eh_app2, ?Eh_snoc, E; cbn [edg]; lia|lia
  |let l := fresh in let n := fresh in let r := fresh in intros l n r; cbv beta; rewrite Nat.sub_0_r; apply evstep_refl'; first [refine (pure_mk _ Hd X _ _ l n _ (inOK_k _ X NE) _); reflexivity|refine (pure_end true Hd X _ _ l n _ _); reflexivity|refine (pure_end false Hd X _ _ l n _ _); reflexivity]] end.
Lemma marker_t1_g2_law Hd X : hok Hd = true -> X <> [] -> (0 <= Ew X)%Z ->
  exists Z k c, Z <> [] /\ length Z = S (length X) /\ (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 2) + 4)%Z /\ c <= 4 /\
    forall l n r, cfgK K1 Hd X l n ([S0]^^2 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgK K1 Hd Z l (3 * k + n) r.
Proof.
  intros HH NE V. pose proof (hok_le Hd HH) as OK.
  destruct (jump_any false t1 Hd 0 X OK (or_intror eq_refl) NE ltac:(lia)) as (j & EY & LY & NoB & _ & Norm). set (Y := itw j X) in *.
  destruct (rnd (Y ++ [pDp])) as [[Z c] e] eqn:E. destruct (rndc_law _ true Z c e (noBp_snoc Y NoB) E) as (L & -> & EZ & _).
  (* the register does not carry out of its last digit: its value is not negative *)
  assert (c = false) as ->.
  { destruct c; [exfalso|reflexivity]. pose proof (ne_len X Y NE LY) as NY.
    destruct (carry_top _ _ _ E) as [F|[v F]]; (destruct Y as [|y Y']; [exact (NY eq_refl)|]); [discriminate|]. injection F as Ey _. rewrite Ey in EY. pose proof (Ew_Dp Y'). lia. }
  rewrite Ew_app in EZ. rewrite length_app in L. cbn [Ew edg length b2z] in *. change (4 ^ Z.of_nat 1)%Z with 4%Z in EZ.
  exists Z, (S j), 4. split; [intros ->; cbn [length] in L; lia|]. split; [lia|].
  split; [unfold Eh in *; replace (length Z) with (S (length X)) by lia; rewrite p4S; lia|]. split; [lia|]. intros l n r.
  replace (3 * S j + n) with (3 + (3 * j + n)) by lia. eapply evstep_trans; [apply Norm|]. apply progress_evstep.
  exact (wcontact Hd Y l _ r OK NoB Z false true E).
Qed.
(* what every row shares: the bounds of its numbers, the residue it leaves, and the room between the two kinds *)
Definition rk k := if isV k then 0 else 2.
Definition half (e : row) : Z := if turn e then 2%Z else 1%Z.
Definition kp k : Z := if isV k then 256%Z else 32%Z.
Lemma row_fact k w b z e : b < 4 -> (0 <= z)%Z -> reads k w b z = Some e ->
  (0 <= low e /\ 0 <= fee e /\ -256 <= plus e <= 152)%Z /\ more e <= 3 /\
  (if turn e then (-96 <= plus e <= 16)%Z /\ rk k + 2 <= 2 * more e + rk (kind e) /\ (2 * (kp (kind e) + 96) <= p4 (more e) * kp k)%Z /\
     (2 <= more e /\ (plus e mod 8 = 0)%Z \/ more e = 0 /\ b = 1 /\ plus e = 3%Z)
   else rk k + 1 <= 2 * more e + rk (kind e) /\ (kp (kind e) + 96 <= p4 (more e) * kp k)%Z /\ ((p4 (more e) * Z.of_nat b - plus e) mod 4 = 0)%Z).
Proof.
  intros B Z0. pose proof (passes_nn z Z0).
  destruct k, w; destruct b as [|[|[|[|b]]]]; intro E; (discriminate E || (exfalso; clear - B; lia) || clear B); apply Some_inj in E; subst e;
    cbn [low fee plus more turn kind rk kp isV]; rewrite ?p4_0, ?p4_1, ?p4_2, ?p4_3; repeat split; lia.
Qed.
Theorem read_run k Hd q Iv w g e : reads k w (bres Iv) (Z.of_nat q) = Some e -> Room e (k, Hd, q, Iv) (Z.of_N g) ->
  hok Hd = true -> LandsAll k (kind e) Hd q Iv (N.to_nat g) (fun r => cells w *> [S0]^^(N.to_nat g) *> r) (fun r => r) (next e (k, Hd, q, Iv) (Z.of_N g)).
Proof.
  intros H [F R] HH. destruct (bres_spec Iv) as (_ & _ & Hb).
  destruct (row_fact _ _ _ _ _ Hb (Zle_0_nat q) H) as (B & _).
  split.
  { unfold roomy in R. destruct (turn e); [|lia]. destruct R as (Q2 & hi & S & P).
    pose proof (four_pos (more e)). assert (0 <= hi)%Z by nia. pose proof (four_pos q). unfold lval. destruct Hd as [|hd [|? ?]]; cbn [Span hv] in *; [lia|rewrite fourS; lia|contradiction]. }
  intros X NE LX EX EL. subst q. clear B. assert (LP : 1 <= length X) by (destruct X; [congruence|cbn [length]; lia]). pose proof (four_pos (length X)) as PP.
  pose proof (p4_eq (length X)) as PE. pose proof (fourS (length X)) as PS.
  destruct k, w; destruct (bres Iv) as [|[|[|[|u]]]] eqn:EB; (discriminate H || (exfalso; clear - Hb; lia) || clear Hb); apply Some_inj in H; subst e;
    cbn [turn kind more plus low fee roomy] in F, R.
  (* KE: a pure contact, except a marker at residue three; a wide end turns the register *)
  1: pureR [pC]. 1: pureR [pD]. 1: pureR [pDp]. 1: keeps (marker_tE_g3_law Hd).
  1: pureR [pC; pC; pD]. 1: pureR [pD; pC; pD]. 1: pureR [pDp; pC; pD].
  1: pureR [pC; pD]. 1: pureR [pD; pD]. 1: pureR [pDp; pD].
  1: turned (endword_tE_Dv_law 0). 1: turned (endword_tE_Dv_law 1).
  1: turned (endword_tE_Dv_law 2). 1: turned (endword_tE_Dv_law 3).
  (* K1 *)
  1: pureR [pC]. 1: pose proof (proj2 R eq_refl eq_refl); keeps (marker_t1_odd 0 Hd). 1: keeps (marker_t1_g2_law Hd). 1: pose proof (proj2 R eq_refl eq_refl); keeps (marker_t1_odd 1 Hd).
  1: turned (endword_t1_Dd_law 0). 1: turned (endword_t1_Dd_law 1).
  1: keeps (endword_t1_Db 0 Hd). 1: keeps (endword_t1_Db 1 Hd).
  1: turned endword_t1_Dv_g2_law.
  (* KV *)
  1: pureR [pC]. 1: turned marker_V_g1_law. 1: keepsV VMark 2. 1: keepsV VMark 3.
  1: keeps (endword_V_Dd_g1_law Hd). 1: keepsV VDd 2. 1: keepsV VDd 3. 1: keepsV VDb 2. 1: keepsV VDb 3.
Qed.
End lin3e126_read.
