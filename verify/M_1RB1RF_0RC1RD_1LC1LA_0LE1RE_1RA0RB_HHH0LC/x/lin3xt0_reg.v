From BusyCoq Require BB62 TM.
From L3 Require lin3xs4_reg lin3xs4_parts lin3xs4_tails lin3xt0_rows lin3xt0_num lin3xt0_tall lin3xe2_reg lin3e20_zone lin3e223_place lin3e257_budget lin3e257_measured lin3e41_tow lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_pass lin3ex4_root lin3f27_link lin3i22_rear lin3i42_link lin3i48_level lin3r_rules lin3v05_end lin3w11_rows lin3w12_rowg lin3w23_marker lin3w41_band lin3w43_face lin3w48_c_w12_level lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w43_level lin3w48_fast lin3w54_wfast lin3x05_case lin3x05_cross lin3x05_guard lin3x05_pass lin3x05_shape lin3x05_site lin3xd7_root lin3xd9_reg lin3xe0_reg lin3xe2_num lin3xe2_reg lin3xe2_rows lin3xe6_odd lin3xf5_kid lin3xg0_reg lin3xg0_rest lin3xh1_reg lin3xh1_root lin3xi2_face lin3xi2_num lin3xi9_reg lin3xm8_reg lin3xo5_root lin3xp0_reg lin3xp1_reg lin3xp1_stop lin3xp7_gone lin3xs4_more lin3xs4_parts lin3xs4_product lin3xs4_roots lin3xs4_rows lin3xs4_stop lin3xs4_tails lin3y03_gap lin3y04_switch.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
From L3 Require Import lin3xe2_num.
Local Open Scope nat_scope.
From L3 Require Import lin3xs4_reg lin3xt0_rows.
(* lin3xt0_reg (stage lin3xt0): the THINNEST branch to test the tall-row part on a whole regular level: lin3xs4_reg's product checker
   (stop, plain root, second row: its own tests) with the tail tested by lin3xt0_rows (old kinds or Tall) in place of lin3xs4_reg.tailT.
   In the product form this is simply one more ROWS part: lin3xt0_rows.tail_rest is a RestOK. *)
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation F1 := lin3f27_link.F1.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Fixpoint fillT (n:nat) (M:Z) (us:list (Z*tkind)) : list (Z*tkind) := match n with O=>nil | S m => match us with
 | (U,kd)::t => (U,kd)::fillT m ((U-9)/4)%Z t | nil => (M,Old lin3xe2_num.Norm)::fillT m ((M-9)/4)%Z nil end end.
Lemma fillT_len n : forall M us,length (fillT n M us)=n.
Proof. induction n as [|n IH];intros M us;[reflexivity|]. destruct us as [|[U kd] t];cbn [fillT length];rewrite IH;reflexivity. Qed.
Definition tailTT (k z:nat) (X U2:Z) (f2:lin3f27_link.front) (rows:list (Z*tkind)) : bool := match rows with nil => false | (U3,k3)::us =>
 let M4:=((U3-9)/4)%Z in let vs:=fillT (S z) M4 us in let M3:=((U2-9)/4)%Z in let f3:=nextT f2 U3 M3 k3 in let tb:=table k X (3+z) in
 (9<=?U2)%Z &&& thirdTT k X U3 M3 k3 (getE k X tb 1) &&& lin3xe2_reg.endT f3 (upFT f3 M4 vs) &&& upTT k X (getE k X tb) 0 M4 vs end.
Lemma upTT_ext k X tb tb' : (forall j,tb j=tb' j) -> forall us i M,upTT k X tb i M us=upTT k X tb' i M us.
Proof. intros E us. induction us as [|[U kd] us IH];intros i M;[reflexivity|]. cbn [upTT]. rewrite E,IH. reflexivity. Qed.
Definition notZero (kd:secKind) : bool := match kd with SZero => false | _ => true end.
Definition tallLevelT (n0 z:nat) (t:ProdLevel) (rows:list (Z*tkind)) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in
 let U2:=fst (pTwo t) in let kd:=snd (pTwo t) in
 numT k z t &&& (if oneStop n0 (pS t) (pQ t) then true else twoStop n0 (pS t) (pQ t)) &&&
 plainR (pR t) &&& rootT k (pR t) (pC t) &&& notZero kd &&& secT k X F U2 kd &&& tailTT k z X U2 (secF U2 kd) rows.
Theorem tail_okT n0 z U2 f2 rows : let k:=level (S n0) in k=z+7 -> (Z.of_nat z+16<=1000000)%Z -> Z.of_nat (lin3e653_start.horizonX k)=U2 -> tailTT k z (scaleT k) U2 f2 rows=true ->
 lin3xs4_parts.TailLaw n0 z (lin3xe2_rows.tailX k z) /\ lin3xs4_parts.RestOK n0 z f2 (lin3xe2_rows.tailX k z).
Proof.
 intros k Kz Zb E2 T. assert (K:7<=k) by (clear - Kz;lia). pose proof (scale_ok k) as EX. unfold tailTT in T. destruct rows as [|[U3 k3] us];[discriminate T|]. cbv zeta in T.
 rewrite get_eq in T. rewrite (upTT_ext k (scaleT k) (getE k (scaleT k) (table k (scaleT k) (3+z))) (direct k (scaleT k)) (fun j=>get_eq k (scaleT k) (3+z) j)) in T.
 apply both in T. destruct T as (T & Tu). apply both in T. destruct T as (T & Te). apply both in T. destruct T as (N9 & T3). apply Z.leb_le in N9.
 assert (EM:Z.of_nat (lin3e565_tail.thirdLength (lin3e653_start.horizonX k))=((U2-9)/4)%Z) by exact (lin3w48_c_w12_level.length_at _ _ E2 ltac:(clear - E2 N9;lia)).
 rewrite <-EM in T3,Te.
 assert (La:List.last (nextT f2 U3 (Z.of_nat (lin3e565_tail.thirdLength (lin3e653_start.horizonX k))) k3::upFT (nextT f2 U3 (Z.of_nat (lin3e565_tail.thirdLength (lin3e653_start.horizonX k))) k3) ((U3-9)/4) (fillT (S z) ((U3-9)/4)%Z us)) f2=F1).
 { pose proof (lin3xe2_reg.end_ok _ _ (f2,3) Te) as E. rewrite last_map in E. exact E. }
 destruct (tail_rest k z _ U3 k3 (fillT (S z) ((U3-9)/4)%Z us) f2 Kz ltac:(clear - Kz Zb;lia) EX T3 (fillT_len _ _ _) Tu La) as (O & L & G & Lk).
 split;[exact (lin3xs4_tails.tail_law n0 z Kz O)|]. split;[exact L|]. split;[exact G|exact Lk].
Qed.
Theorem tall_step n0 z t rows (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> tallLevelT n0 z t rows=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold tallLevelT,numT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Tl). apply both in H. destruct H as (H & Se). apply both in H. destruct H as (H & Nz). apply both in H. destruct H as (H & Ro).
 apply both in H. destruct H as (H & Pl). apply both in H. destruct H as (H & St).
 do 4 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in H. rename H into Kz. apply Nat.leb_le in A2. apply Z.leb_le in A,A0,A1. rename A2 into Z1.
 assert (K:7<=k) by (clear - Kz;lia).
 destruct (root_ok k (pR t) (pC t) K Ro) as (V & P64 & _).
 assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A0;lia).
 pose proof (final_ok k (pC t) ltac:(clear - A0;lia) V) as EF.
 assert (Sp:exists mm,lin3xs4_stop.StopOK (S n0) z mm /\ lin3xs4_parts.Vis n0 mm).
 { destruct (oneStop n0 (pS t) (pQ t)) eqn:O.
   - destruct (one_stop n0 z Kz Z1 P64 _ _ O) as (VQ & Sk). exists (S (lastTurn k)). split;[apply Sk;[fold k in VQ;fold k;clear - V VQ A;lia|exact Big]|]. left;reflexivity.
   - destruct (two_stop n0 z Kz Z1 P64 _ _ St) as (VQ & Sk). destruct (Sk ltac:(fold k in VQ;fold k;clear - V VQ A;lia)) as (Sk1 & Pos).
     exists (S (S (lastTurn k))). split;[exact Sk1|]. right. exact (conj eq_refl Pos). }
 destruct Sp as (mm & Sk & Vi).
 pose proof (cap_ok z A1) as Zb.
 destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & La & _ & Rk).
 destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So).
 destruct (tail_okT n0 z _ _ rows Kz A1 E2 Tl) as (T1 & T2).
 exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ w2 _ _ Sk (Rk mm) La S2 (So _) T1 T2 src Start Nx).
Qed.
