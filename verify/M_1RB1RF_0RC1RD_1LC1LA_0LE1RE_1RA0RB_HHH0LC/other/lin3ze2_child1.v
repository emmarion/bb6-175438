(* lin3ze2_child1, by hand (stage lin3ze2): THE SHAPE OF A CHILD'S READING, shared by the cases of lin3ya4_short0.ShortRead.
   reach P mg f S0 y s : the child's register (StepOKL) reads the slot S0 from s at place y and stands on front f, at most 4P+13 later (lin3xz1_walk.readsTo with StepOKL and head digits exchanged; the exit is not before y);
   zeroL : from KE at y or KV at y+1, head 0 (lin3ya8_z_xu3_core.frontX 0);   oneL : from K1 at y, head 1;
   zero_read, one_read : they give lin3ya4_short0.zeroReadX and oneRead.   Every size; no row, no level, no test. *)
From L3 Require lin3ya4_short0 lin3f79_base lin3xs6_z_f27_link lin3xs6_z_e714_reserve lin3ya8_z_xu3_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e93_sweep lin3e714_train.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Opaque p4.
Definition reach P mg f (S0:list run->list run) (y:nat) (s:lin3e93_sweep.sst) : Prop := exists o l e y1,lin3f79_base.StepOKL s o l e /\ lin3xs6_z_f27_link.frontAt (mg+1) (Pnx P) f y1 e /\ y<=y1 /\ y1<=y+4*P+13 /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Definition zeroL P mg f S0 : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 0 mg P y s -> reach P mg f S0 y s.
Definition oneL P mg f S0 : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xs6_z_e714_reserve.margin mg (p4 P) K1 1 y 3 s -> reach P mg f S0 y s.
Lemma zero_read P mg f S0 : zeroL P mg f S0 -> lin3ya4_short0.zeroReadX P f S0 mg.
Proof. intros A w s Q Lim H. destruct (A w s Q ltac:(lia) H) as (o & l & e & y & R & M & Y1 & Y2 & D). exists o,l,e,y. split;[exact R|]. split;[exact M|]. split;[lia|exact D]. Qed.
Lemma one_read P mg f S0 : oneL P mg f S0 -> lin3ya4_short0.oneRead P f S0 mg.
Proof. intros A w s Q Lim H. destruct (A w s Q ltac:(lia) H) as (o & l & e & y & R & M & Y1 & Y2 & D). exists o,l,e,y. split;[exact R|]. split;[exact M|]. split;[lia|exact D]. Qed.
