From L3 Require lin3e35_hcr lin3e35_kap lin3e39_sz lin3e41_fin lin3e42_fast lin3e305_room lin3e309_factors lin3i43_cut lin3w13_rootg lin3h78_sharp lin3h78_wide lin3w07_sharp lin3e669_origin lin3e566_weight lin3exv_law lin3e549_second.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e547_product lin3e549_second lin3e555_order lin3e573_order lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque lamT.
Unset Lia Cache.
Unset Nia Cache.
(* lin3exv_rows (worker FOUR).  Q30: THE NEXT ROW'S MARKER 0 IS FOUR TIMES THE VALUE, level k and row index j variables.  Coordinates: j = row - 2 (lin3w11_rows.isRow), the root row is lowD k 3.
   four_exact / root_four_exact: the exact identity on masses.  At t: the row at date 4t, marker 2t (its price at a date 0 mod 4); the root at date 4t-1, marker 2t (its EXTRA marker (C+1)/2 at C = 3 mod 4);
   the next row at date t-3, marker 0. *)
Lemma lam_S i : lamT (S i)=mm (lamT i)*mm (lamT i). Proof. exact (next_square (lamT i)). Qed.
Lemma size_S k i : 4^Z.of_nat (PL k (S i))=65536*(4^Z.of_nat (PL k i))^4. Proof. exact (lin3h78_sharp.pow_next (PL k i)). Qed.
Lemma kap_unit k i : (3<=k)%nat ->
 kapT k (S i)=Sp (lamT i)*((lamT i-1)*(64*4^Z.of_nat (PL k (S i))-18*Z.of_nat (PL k (S i))-17)+10*kapT k i).
Proof.
 intro K. pose proof (lin3e305_room.cost_all _ (lin3e42_fast.regA_PL k (S i) K)) as C.
 change (kapT k (S i)) with (kapLv (lamT i) (kapT k i) (PL k (S i))).
 pose proof (kapLv_form (lamT i) (kapT k i) (PL k (S i)) 0) as B. rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B. unfold Sp,mm.
 replace (0-4-lin3e39_sz.CONL (PL k (S i))) with (64*4^Z.of_nat (PL k (S i))-18*Z.of_nat (PL k (S i))-17) by lia. reflexivity.
Qed.
Lemma cr_small k : (7<=k)%nat -> 0<=lin3e35_hcr.crK k<=4^Z.of_nat (lin3e35_kap.PK k)/16.
Proof.
 intro K. pose proof (lin3w07_sharp.base_big k K) as W. rewrite lin3e309_factors.base_four. unfold lin3e309_factors.base_power in *. unfold lin3e35_hcr.crK.
 replace (16*(2^pK k)^4) with ((2^pK k)^4*16) by ring. rewrite Z.div_mul by lia.
 assert (E:2^Z.of_nat (lin3e35_kap.PbK k)=2*2^pK k).
 { unfold lin3e35_kap.PbK,pK. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
 assert (F:4^Z.of_nat k<=2^pK k).
 { change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;[lia|]. unfold pK,lin3e35_kap.P0K.
   pose proof (lin3e35_hcr.lK_Z k ltac:(lia)) as L. assert (Z.of_nat k<4^Z.of_nat k) by (apply Z.pow_gt_lin_r;lia). rewrite N_nat_Z. lia. }
 rewrite E. assert (0<4^Z.of_nat k) by (apply Z.pow_pos_nonneg;lia). change (2^9) with 512 in W. set (w:=2^pK k) in *. clearbody w.
 replace (w^4) with (w*(w*(w*w))) by ring. assert (262144<=w*w) by nia. assert (w*262144<=w*(w*w)) by (apply Z.mul_le_mono_nonneg_l;lia). nia.
Qed.
Theorem kap_small k i : (7<=k)%nat -> 0<=kapT k i<=(lamT i-1)*(65*4^Z.of_nat (PL k i)).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (cr_small k K) as C. change (PL k 0) with (lin3e35_kap.PK k). change (kapT k 0) with (kap2K k). rewrite kap2K_G.
   pose proof (lin3e305_room.cost_all _ (lin3e42_fast.regA_PL k 0 ltac:(lia))) as Co. change (PL k 0) with (lin3e35_kap.PK k) in Co.
   pose proof (kapLv_form 256 (lin3e35_hcr.crK k) (lin3e35_kap.PK k) 0) as B. rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B.
   pose proof (lin3e305_room.wide_size _ (proj1 (lin3e42_fast.regA_PL k 0 ltac:(lia)))) as Wd. change (PL k 0) with (lin3e35_kap.PK k) in Wd.
   change (lamT 0) with 68317413376. change ((4*256+1)*(256*muL 256+1)) with 267911425.
   pose proof (Z.mul_div_le (4^Z.of_nat (lin3e35_kap.PK k)) 16 ltac:(lia)). set (A:=4^Z.of_nat (lin3e35_kap.PK k)) in *. set (q:=A/16) in *. clearbody A q. lia.
 - rewrite (kap_unit k i ltac:(lia)),lam_S. set (l:=lamT i) in *. pose proof (lam_big i) as L. fold l in L. pose proof (sp_unit l) as U. pose proof (sp0 l L) as S0.
   pose proof (lin3e305_room.wide_size _ (proj1 (lin3e42_fast.regA_PL k (S i) ltac:(lia)))) as Wd.
   assert (Pp:1<=4^Z.of_nat (PL k i)) by (apply (Z.pow_le_mono_r 4 0);lia).
   assert (Pn:650*4^Z.of_nat (PL k i)<=4^Z.of_nat (PL k (S i))).
   { rewrite size_S. set (y:=4^Z.of_nat (PL k i)) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by nia. nia. }
   set (X:=4^Z.of_nat (PL k (S i))) in *. set (Y:=4^Z.of_nat (PL k i)) in *. set (P:=Z.of_nat (PL k (S i))) in *. assert (P0:0<=P) by (unfold P;lia). clearbody X Y P l.
   change (2^20) with 1048576 in L.
   assert (Up:(l-1)*(64*X-18*P-17)+10*kapT k i<=(l-1)*(65*X)).
   { apply Z.le_trans with ((l-1)*(64*X)+10*((l-1)*(65*Y)));[|replace ((l-1)*(64*X)+10*((l-1)*(65*Y))) with ((l-1)*(64*X+650*Y)) by ring;apply Z.mul_le_mono_nonneg_l;lia].
     assert ((l-1)*(64*X-18*P-17)<=(l-1)*(64*X)) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
   split.
   + apply Z.mul_nonneg_nonneg;[lia|]. assert (0<=(l-1)*(64*X-18*P-17)) by (apply Z.mul_nonneg_nonneg;lia). lia.
   + rewrite <-U. replace (Sp l*(l-1)*(65*X)) with (Sp l*((l-1)*(65*X))) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Theorem mm_small k i : (7<=k)%nat -> mm (lamT i)<=4^Z.of_nat (PL k i).
Proof.
 intro K. induction i as [|i IH].
 - apply Z.le_trans with (4^976);[vm_compute;discriminate|]. apply Z.pow_le_mono_r;[lia|]. pose proof (proj1 (regPL k 0 ltac:(lia))). lia.
 - rewrite size_S,lam_S. set (y:=4^Z.of_nat (PL k i)) in *. pose proof (lam_big i) as L. pose proof (proj1 (mm_big _ L)) as M. change (2^41) with 2199023255552 in M.
   set (m:=mm (lamT i)) in *. clearbody m y. assert (A:mm (m*m)<=4*((m*m)*(m*m))) by (unfold mm,muL;assert (0<=m*m) by nia;lia).
   assert (B:m*m<=y*y) by (apply Z.mul_le_mono_nonneg;lia). assert (C:(m*m)*(m*m)<=(y*y)*(y*y)) by (apply Z.mul_le_mono_nonneg;nia).
   replace (y^4) with ((y*y)*(y*y)) by ring. assert (0<=(y*y)*(y*y)) by nia. lia.
Qed.
Lemma gain_even l t : (0<l) -> gainAt l (4*t) (2*t)=mm l^Z.of_nat (2*t).
Proof. intro L. unfold gainAt,mm. replace (4*t-2*t)%nat with (2*t)%nat by lia. rewrite Z.pow_mul_l. ring. Qed.
Lemma gain_root l t : (1<=t)%nat -> l*gainAt l (4*t-1) (2*t)=mm l^Z.of_nat (2*t).
Proof.
 intro T. unfold gainAt,mm. replace (4*t-1-2*t)%nat with (2*t-1)%nat by lia. rewrite Z.pow_mul_l.
 replace (Z.of_nat (2*t)) with (Z.succ (Z.of_nat (2*t-1))) by lia. rewrite (Z.pow_succ_r l) by lia. ring.
Qed.
Lemma gain_base l h : gainAt l h 0=l^Z.of_nat h.
Proof. unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
Lemma power_split m t : (3<=t)%nat -> m^3*((m*m)^Z.of_nat (t-3)*m^3)=m^Z.of_nat (2*t).
Proof.
 intro T. replace (m*m) with (m^2) by ring. rewrite <-Z.pow_mul_r by lia. rewrite <-!Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma row_mass_at k j d r u i : isRow k j d r -> (i<=u)%nat ->
 (lamT (S j)-1)*valueAt d r u i+kapT k (S j)=gainAt (lamT (S j)) u i*massR k j.
Proof. intros (D & El & Ek & Ep & Em) I. pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite Em,El,Ek in V. exact V. Qed.
Lemma root_mass_at k u i : (7<=k)%nat -> (i<=u)%nat ->
 (lamT 0-1)*valueAt (lowD k 3) (due k 0) u i+kapT k 0=gainAt (lamT 0) u i*startMass k.
Proof.
 intros K I. pose proof (proj1 (proj1 (lin3e669_origin.bottom_ready k K))) as D.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) u i D I) as V. rewrite lin3w13_rootg.cap_row,lin3w13_rootg.mass_row,lin3w13_rootg.lam_row in V. exact V.
Qed.
(* THE EXACT IDENTITY, row j to row j+1 *)
Theorem four_exact k j d r d' r' t : (7<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (3<=t)%nat ->
 let l:=lamT (S j) in let X:=4^Z.of_nat (dP d) in
 mm l^3*((lamT (S (S j))-1)*valueAt d' r' (t-3) 0+kapT k (S (S j)))=Sp l*Gr l X*((l-1)*valueAt d r (4*t) (2*t)+kapT k (S j)).
Proof.
 intros K R R' T l X. unfold l,X. clear l X. rewrite (row_mass_at k j d r (4*t)%nat (2*t)%nat R ltac:(lia)),(row_mass_at k (S j) d' r' (t-3)%nat 0%nat R' ltac:(lia)).
 destruct R as (_ & _ & _ & Ep & _). rewrite Ep. pose proof (lamT_ge (S j)) as L. rewrite gain_base,gain_even by lia. cbn [massR]. rewrite child_form,(lam_S (S j)).
 rewrite <-(power_split (mm (lamT (S j))) t T). ring.
Qed.
Lemma root_alg l N M B G0 x3 S G : l<>0 -> l*B=x3*(S*G*M) -> l*G0=x3*(N*x3) -> x3*(N*B)=S*G*(G0*M).
Proof.
 intros L EB EG. apply (Z.mul_reg_l _ _ l L). replace (l*(x3*(N*B))) with (x3*N*(l*B)) by ring. rewrite EB.
 replace (l*(S*G*(G0*M))) with (S*G*M*(l*G0)) by ring. rewrite EG. ring.
Qed.
Lemma base_child k : lamT 0*basePrice k=mm (lamT 0)^3*(Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (upperP k))*startMass k).
Proof.
 unfold basePrice. rewrite factor_form. change lam2 with (lamT 0). generalize (Sp (lamT 0)) (Gr (lamT 0) (4^Z.of_nat (upperP k))) (startMass k).
 unfold mm. generalize (muL (lamT 0)). generalize (lamT 0). clear. intros l u s g m. ring.
Qed.
Theorem root_four_exact k d' r' t : (7<=k)%nat -> isRow k 0 d' r' -> (3<=t)%nat ->
 let l:=lamT 0 in let X:=4^Z.of_nat (upperP k) in
 mm l^3*((lamT 1-1)*valueAt d' r' (t-3) 0+kapT k 1)=Sp l*Gr l X*((l-1)*valueAt (lowD k 3) (due k 0) (4*t-1) (2*t)+kapT k 0).
Proof.
 intros K R' T l X. unfold l,X. clear l X. rewrite (root_mass_at k (4*t-1)%nat (2*t)%nat K) by lia. rewrite (row_mass_at k 0 d' r' (t-3)%nat 0%nat R' ltac:(lia)).
 rewrite gain_base,(lam_S 0). pose proof (base_child k) as B. pose proof (gain_root (lamT 0) t ltac:(lia)) as G. rewrite <-(power_split (mm (lamT 0)) t T) in G.
 change (massR k 0) with (basePrice k). refine (root_alg (lamT 0) _ _ _ _ _ _ _ _ B G). pose proof (lamT_ge 0) as L. intro Z0. rewrite Z0 in L. apply L. reflexivity.
Qed.
