(* 6 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import e105_to_e608_balance e110_to_h08_path e126_to_e402_gate e131_to_f44_vnil e138_to_e758_atom e184_to_e227_upper
 e213_to_e221_partial e227_to_e335_child e227_to_e610_mature e239_to_e506_start e409_to_h50_bridge e472_to_e741_even e491_to_e706_join
 e51_to_e111_item e586_to_e762_edge e74_to_e196_spill e87_to_e608_exact e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e476_entries.
Import String lin3e476_step.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e366_join.depthD lin3e371_drain.throughD lin3e373_return.jumpSize lin3e218_return.depth.
Lemma reserve_true q : q-17=reserve_at true q.
Proof. reflexivity. Qed.
Lemma reserve_false q : q-16=reserve_at false q.
Proof. reflexivity. Qed.
End lin3e476_entries.

Module lin3e599_stop.
Import lin3e549_bounds lin3e599_pending.
Local Opaque lin3e227_relay.balanceAt lin3e41_tow.zoneT lin3e582_path.shortPath lin3e223_place.upperP lin3e584_plan.altitude
 lin3e597_height.contactHeight.
Definition requestDate := callDate askDate.
End lin3e599_stop.

Module lin3e608_transfer.
Import lin3e93_sweep lin3e608_map.
Definition sweepDigit (bare:bool) totalDigit counterDebt :=
 exitDigit bare ((totalDigit+4-counterDebt) mod 4).
Lemma finite_charge total I :
 chargeDigit (Z.of_nat total+I)=(total mod 4+4-bres I) mod 4.
Proof.
 destruct (bres_spec I) as (d & D & B). unfold chargeDigit.
 apply Nat2Z.inj. rewrite Nat2Z.inj_mod. rewrite Nat2Z.inj_sub by lia.
 rewrite !Nat2Z.inj_add,Nat2Z.inj_mod. lia.
Qed.
End lin3e608_transfer.

Module lin3e618_stamp.
Import lin3e197_guard lin3r_rules lin3e221_loop lin3e476_step lin3e606_gate lin3e93_sweep lin3e573_guard lin3e91_sweep lin3e96_ind lin3e107_cfold
 lin3e91_chain lin3e608_map lin3e608_exact lin3e608_fold lin3e608_transfer lin3e618_gap.
Local Opaque p4 minGap thrD.
Theorem fold_amount m bare p total J src :
 foldGate m bare p total J src ->
 exists gate t,src -[tm]->* gate /\ stamped m bare p t gate /\
 stampedGap m bare p t=entryGap m bare p total J /\
 chargeDigit t=chargeDigit (Z.of_nat total+J).
Proof.
 intros [q s W G n obj len h I R A S0a H P B|q s W G n obj len c r I R A X O Q C Cost F].
 - destruct (marker_exact m s obj len h q I W G n A S0a H (proj1 R) P)
     as (c & Run & Form & E).
   unfold mass in B. rewrite <-E in B.
   eexists. eexists. split;[exact (progress_evstep _ _ _ Run)|].
   split;[exact (markerGate m q c R Form B)|]. split;[|exact (marker_digit c q _ E)].
   unfold stampedGap,entryGap,foldChange,mass. unfold aO in E.
   rewrite N2Z.inj_add in E. change (Z.of_N (4+3*1)) with 7%Z in E. lia.
 - destruct (X W G A (Lpin m) n 0inf) as (Y & D & a & Rep0 & Run & E).
   eexists. eexists. split;[exact Run|]. split;[exact (frozenGate m q c r I Y D a R O Q C Cost F Rep0)|].
   unfold entryGap,mass. rewrite <-E. split;[|reflexivity].
   change (Z.of_nat (a+cl K1 [] Y+N.to_nat D)+I-4*Z.of_nat q-6+minGap m-thrD m=
     Z.of_nat (a+cl K1 [] Y+N.to_nat D)+I+(-6-4*Z.of_nat q)+minGap m-thrD m)%Z. ring.
Qed.
Theorem exact_fields m bare q total I src :
 3<=m -> c0 -[tm]->+ src -> foldGate m bare q total I src ->
 nextHeight (level m)+3<=reserve_at bare q ->
 exists gd dst,src -[tm]->+ dst /\ Z.of_nat gd=entryGap m bare q total I /\
 LevelInv m bare q gd (sweepDigit bare (total mod 4) (bres I)) dst.
Proof.
 intros M B F L. destruct (fold_amount _ _ _ _ _ _ F) as (gate & t & Run & G & E & D).
 destruct (sweep_amount _ _ _ _ _ M (progress_evstep_trans _ _ _ _ B Run) G L)
   as (gd & dst & P & H & A).
 rewrite mark_digit,D,finite_charge in A.
 exists gd,dst. exact (conj (evstep_progress_trans _ _ _ _ Run P) (conj (eq_trans H E) A)).
Qed.
End lin3e618_stamp.

Module lin3e681_map.
Import lin3e618_gap lin3e608_transfer lin3e93_sweep.
Local Opaque lin3e35_kap.P0K lin3e476_step.reserve_at p4 lin3e197_guard.minGap lin3e91_chain.thrD lin3e606_gate.LevelInv sweepDigit.
Definition outDigit t T I := sweepDigit t (T mod 4) (bres I).
Definition outGap m t u T I := Z.to_nat (entryGap m t u T I).
End lin3e681_map.

Module lin3e683_wake.
Import lin3e107_sweep lin3e126_foldz lin3e131_foldw lin3e133_foldv lin3e93_sweep lin3e51_wakef lin3e683_rank.
Lemma wake_E s p g t : vfrz s p g=Some t -> rank s<=rank t<=rank s+2.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrz. cbv zeta. intro H.
 destruct k;destruct hd as [|x [|y hd]];try discriminate H;price_branches H.
Qed.
Lemma wake_X s p g t : vfrzX s p g=Some t -> rank s<=rank t<=rank s+2.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrzX. cbv zeta. intro H.
 destruct k;[exact (wake_E _ _ _ _ H)| |];destruct hd as [|x [|y hd]];price_branches H.
Qed.
Lemma wake_Z s p g t : vfrzZ s p g=Some t -> rank s<=rank t<=rank s+2.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrzZ. destruct k;try apply wake_X.
 destruct (bres I =? 2);[|apply wake_X].
 destruct (bchkG p g);[|discriminate]. unfold frz2F. intro H.
 destruct hd as [|x [|y hd]];price_branches H.
Qed.
Lemma wake_1 hd q I p t :
 let s:=(K1,hd,q,I) in frz1F hd q I p=Some t -> rank s<=rank t<=rank s+2.
Proof.
 unfold frz1F. cbv zeta. intro H. destruct hd as [|x [|y hd]];price_branches H.
Qed.
Lemma wake_3 hd q I p t :
 let s:=(KV,hd,q,I) in frzv3F hd q I p=Some t -> rank s<=rank t<=rank s+2.
Proof.
 unfold frzv3F. cbv zeta. intro H. destruct hd as [|x [|y hd]];price_branches H.
Qed.
Lemma wake_W s p g t : vfrzW s p g=Some t -> rank s<=rank t<=rank s+2.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrzW. destruct k;[apply wake_Z| |].
 - destruct (bres I =? 1);[|apply wake_Z]. destruct (bchk p g);[apply wake_1|discriminate].
 - destruct ((bres I =? 2)||(bres I =? 3))%bool;[|apply wake_Z].
   destruct (bchk p g);[apply wake_3|discriminate].
Qed.
Lemma wake_V s p t : vfrzV p s=Some t -> rank s<=rank t<=rank s+2.
Proof.
 destruct s as [[[k hd] q] I]. unfold vfrzV. destruct k;[discriminate| |].
 - destruct (bres I =? 1);[apply wake_1|discriminate].
 - destruct ((bres I =? 2)||(bres I =? 3))%bool;[apply wake_3|discriminate].
Qed.
End lin3e683_wake.
