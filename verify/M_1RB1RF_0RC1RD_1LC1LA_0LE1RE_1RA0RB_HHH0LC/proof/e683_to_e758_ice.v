(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e138_to_e758_atom e476_to_e683_wake e51_to_e111_item
 e51_to_e93_frz e77_to_perf_ta e84_to_zq_form e93_to_e612_life.
From L3 Require lin3e758_floor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e683_item.
Import lin3e17_val lin3e107_sweep lin3e126_foldz lin3e131_foldw lin3e133_foldv lin3e51_sweepv lin3e683_rank lin3e683_wake lin3e136_foldv lin3e93_sweep.
Local Opaque vmk vtrain vend vendV vfrzW vfrzV rank.
Definition objectCount o :=
 match o with
 | ZO (OB p _) => p
 | ZO (OA hs _) | ZO (OT hs _) | ZV hs _ => S (length hs)
 end.
Definition itemCount it :=
 match it with VW (WO o)=>objectCount o | VW (WM _)=>1 | VV p _=>S p end.
Lemma debit_W s p : p<=S (pW s p) /\ pW s p<=p.
Proof.
 unfold pW,pZ,pX. destruct (isW s),(isZ s),(isV (kOf s));lia.
Qed.
Theorem object_rank s o t :
 vobjW s o=Some t ->
 rank s+objectCount o<=rank t<=rank s+2*objectCount o+5.
Proof.
 intro H. destruct o as [[hs g|p g|hs g]|hs g];cbn [objectCount vobjW vobjZ vobj] in *.
 - destruct (vtrain s hs) as [u|] eqn:B;[|discriminate].
   pose proof (train_rank _ _ _ B). pose proof (end_rank _ _ _ _ H). lia.
 - destruct (vfrzW s p g) as [u|] eqn:B;[|discriminate].
   destruct (vtrain u (dtsN (pW s p))) as [v|] eqn:C;[|discriminate].
   pose proof (train_rank _ _ _ C) as T. rewrite dtsN_length in T.
   pose proof (wake_W _ _ _ _ B). pose proof (end_rank _ _ _ _ H).
   pose proof (debit_W s p). lia.
 - destruct (vtrain s hs) as [u|] eqn:B;[|discriminate].
   pose proof (train_rank _ _ _ B). pose proof (end_rank _ _ _ _ H). lia.
 - destruct (vtrain s hs) as [u|] eqn:B;[|discriminate].
   pose proof (train_rank _ _ _ B). pose proof (v_end_rank _ _ _ H). lia.
Qed.
Theorem item_rank s it t :
 vitemV s it=Some t ->
 rank s+itemCount it<=rank t<=rank s+2*itemCount it+5.
Proof.
 destruct it as [[o|h]|p g];intro H.
 - exact (object_rank s o t H).
 - pose proof (marker_rank s h t H). cbn [itemCount]. lia.
 - change ((if 1<=?p then vwordV p s g else None)=Some t) in H.
   destruct (1<=?p);[|discriminate]. unfold vwordV in H.
   destruct (vfrzV p s) as [u|] eqn:B;[|discriminate].
   cbn [vobjZ] in H. destruct (vtrain u (dtsN p)) as [v|] eqn:C;[|discriminate].
   pose proof (train_rank _ _ _ C) as T. rewrite dtsN_length in T.
   pose proof (wake_V _ _ _ B). pose proof (v_end_rank _ _ _ H).
   cbn [itemCount]. lia.
Qed.
End lin3e683_item.

Module lin3e758_cost.
Import lin3e107_cfold lin3e126_foldz lin3e683_rank lin3e758_cash lin3e758_atom lin3e93_sweep.
Local Opaque p4 lval rank cash delta valid.
Lemma atom_cost s g t n :
 rank s<rank t -> atom s g t -> n<=16 -> expense s (n+N.to_nat g) t.
Proof.
 intros L [Low High] N. pose proof (cash_pos s). pose proof (cash_gain _ _ L).
 unfold expense. lia.
Qed.
Lemma plus_cost s a t b u :
 expense s a t -> expense t b u -> expense s (a+b) u.
Proof. unfold expense. lia. Qed.
Lemma train_cost hs s t : valid s -> vtrain s hs=Some t -> expense s (tlenN hs) t.
Proof.
 induction hs as [|h hs IH] in s |- *;intros V H;cbn [vtrain tlenN] in *.
 - injection H as <-. unfold expense. lia.
 - destruct (vmk s h) as [u|] eqn:B;[|discriminate].
   refine (plus_cost s _ u _ t (atom_cost s h u 6 _ (marker_atom _ _ _ V B) ltac:(lia)) (IH u _ H)).
   + pose proof (marker_rank _ _ _ B). lia.
   + exact (stay_valid _ _ _ _ V (StepOKC_mk _ _ _ B)).
Qed.
Lemma train_paid hs s t : valid s -> vtrain s hs=Some t -> valid t.
Proof. intros V H. exact (stay_valid _ _ _ _ V (vtrainC_ok hs s t H)). Qed.
Lemma end_cost s o g t n :
 valid s -> vend s o g=Some t -> n<=16 -> expense s (n+N.to_nat g) t.
Proof.
 intros V H L. pose proof (end_rank _ _ _ _ H).
 exact (atom_cost s g t n ltac:(lia) (end_atom _ _ _ _ V H) L).
Qed.
Lemma endV_cost s g t :
 valid s -> vendV s g=Some t -> expense s (10+N.to_nat g) t.
Proof.
 intros V H. pose proof (v_end_rank _ _ _ H).
 exact (atom_cost s g t 10 ltac:(lia) (endV_atom _ _ _ V H) ltac:(lia)).
Qed.
End lin3e758_cost.

Module lin3e758_width.
Import lin3e107_sweep lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e111_conv lin3e213_train lin3e216_room lin3k_phi lin3b1_jump lin3e0_fastphi
 lin3e51_wakef lin3e51_vbf lin3e106_cons lin3e136_gap lin3e93_sweep.
Local Opaque p4.
Lemma linear_power p : (Z.of_nat p<=p4 p)%Z.
Proof.
 induction p;[pose proof (p4_pos 0);lia|].
 rewrite fourS. pose proof (p4_pos p). lia.
Qed.
Lemma cell_rate p : (8*Z.of_nat (Lp p)+4*Z.of_nat p+18<=34*p4 p)%Z.
Proof.
 pose proof (linear_power p). pose proof (p4_Lp p) as E. rewrite fourS in E.
 pose proof (p4_pos p). lia.
Qed.
Lemma skipped_price s p : (Z.of_N (bnW s p)<=34*p4 p)%Z.
Proof.
 pose proof (cell_rate p). pose proof (cell_rate (p-1)).
 pose proof (compare_p4 (p-1) p ltac:(lia)).
 unfold bnW,bnZ,bnX,bneed,bneedG,bneedV.
 rewrite !LpF_eq,!LpN_eq. destruct (isW s),(isZ s),(isV (kOf s));lia.
Qed.
Lemma word_price s p g :
 (Z.of_nat (length (fzBL p (N.to_nat g)))<=68*p4 p + Z.of_N (g-bnW s p))%Z.
Proof.
 pose proof (skipped_price s p). pose proof (cell_rate p). pose proof (rl_fz p).
 unfold fzBL. rewrite !length_app,flat_len,!lpow_length. cbn [length]. lia.
Qed.
Lemma visible_price p g :
 (Z.of_nat (8*Lp p+4*p+14+N.to_nat g)<=68*p4 p + Z.of_N g)%Z.
Proof. pose proof (cell_rate p). pose proof (p4_pos p). lia. Qed.
End lin3e758_width.

Module lin3e758_ice.
Import lin3e17_val lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e133_foldv lin3e51_sweepv lin3e683_rank lin3e683_wake lin3e216_room lin3e683_item
 lin3k_phi lin3e758_cash lin3e133_vlife lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e93_sweep.
Local Opaque p4 rank vmk vtrain vend vendV vfrzW vfrzV.
Lemma wake_low s : valid s -> canStart s -> (-11*cash s<=delta s)%Z.
Proof.
 destruct s as [[[k hd] q] I]. intros V B.
 pose proof (proj2 (valid_bound _ _ _ _ V) B). pose proof (rank_base k hd q I).
 cbn [delta snd]. lia.
Qed.
Lemma frozen_cost s p g n v t :
 valid s -> canStart s -> rank s<=rank v -> rank v<rank t -> p<=rank t ->
 atom v g t -> (Z.of_nat n<=68*p4 p+Z.of_N g)%Z -> expense s n t.
Proof.
 intros V B A H P [_ F] L. pose proof (wake_low s V B).
 pose proof (cash_gain _ _ H).
 assert (Z0:(p4 p<=cash t)%Z) by (apply compare_p4;exact P).
 assert (D:(cash s<=cash v)%Z) by (apply compare_p4;exact A).
 unfold expense. pose proof (cash_pos s). lia.
Qed.
Theorem frozen_B_cost s p g t :
 valid s -> vobjW s (ZO (OB p g))=Some t -> expense s (length (fzBL p (N.to_nat g))) t.
Proof.
 intros A H. cbn [vobjW] in H.
 destruct (vfrzW s p g) as [u|] eqn:E;[|discriminate].
 destruct (vtrain u (dtsN (pW s p))) as [v|] eqn:D;[|discriminate].
 assert (U:valid u).
 { destruct A as (W & G & R). destruct (vfrzWC_ok s p g u E W G R 0inf 0 0inf)
   as (X & Y & a & Rep0 & _). exists X,Y. exact Rep0. }
 pose proof (train_rank _ _ _ D) as T. rewrite dtsN_length in T.
 pose proof (wake_W _ _ _ _ E). pose proof (end_rank _ _ _ _ H). pose proof (debit_W s p).
 exact (frozen_cost s p (g-bnW s p)%N _ v t A (floor_W _ _ _ _ E) ltac:(lia) ltac:(lia)
   ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U D) H) (word_price s p g)).
Qed.
Theorem frozen_V_cost s p g t :
 valid s -> 1<=p -> vwordV p s g=Some t ->
 expense s (8*Lp p+4*p+14+N.to_nat g) t.
Proof.
 intros A L H. unfold vwordV in H.
 destruct (vfrzV p s) as [u|] eqn:E;[|discriminate].
 cbn [vobjZ] in H. destruct (vtrain u (dtsN p)) as [v|] eqn:D;[|discriminate].
 assert (U:valid u).
 { destruct A as (W & G & R). destruct (fzV_fzW _ L) as (Y & EY & _).
   destruct (vfrzV_ok p Y L EY 0 s u E W G R 0inf 0 0inf)
   as (X & F & a & Rep0 & _). exists X,F. exact Rep0. }
 pose proof (train_rank _ _ _ D) as T. rewrite dtsN_length in T.
 pose proof (wake_V _ _ _ E). pose proof (v_end_rank _ _ _ H).
 exact (frozen_cost s p g _ v t A (floor_V _ _ _ E) ltac:(lia) ltac:(lia)
   ltac:(lia) (endV_atom _ _ _ (train_paid _ _ _ U D) H) (visible_price p g)).
Qed.
End lin3e758_ice.
