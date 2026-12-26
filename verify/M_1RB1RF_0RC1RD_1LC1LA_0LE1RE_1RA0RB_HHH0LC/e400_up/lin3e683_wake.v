From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_sweep lin3e126_foldz lin3e131_foldw lin3e133_foldv lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e51_wakef lin3e683_rank.
Local Open Scope nat_scope.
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
